/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Div
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mul
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.decfloat

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x41, 0x57, 0x89, 0xF0, 0x41, 0x56, 0x41, 0x55, 0x45, 0x31, 0xED, 0x41, 0x54, 0x49, 0x89, 0xFC,
    0x55, 0x53, 0x48, 0x81, 0xEC, 0x68, 0x20, 0x00, 0x00, 0x89, 0x54, 0x24, 0x58, 0x89, 0x4C, 0x24,
    0x20, 0x44, 0x89, 0x44, 0x24, 0x54, 0x44, 0x89, 0x4C, 0x24, 0x30, 0xEB, 0x0E, 0x4C, 0x89, 0xE7,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0xBD, 0x01, 0x00, 0x00, 0x00, 0x83, 0xF8, 0x30, 0x75, 0x1D,
    0x49, 0x8B, 0x44, 0x24, 0x08, 0x49, 0x3B, 0x84, 0x24, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xDE, 0x48,
    0x8D, 0x50, 0x01, 0x49, 0x89, 0x54, 0x24, 0x08, 0x0F, 0xB6, 0x00, 0xEB, 0xD8, 0x31, 0xF6, 0x31,
    0xDB, 0x83, 0xF8, 0x2E, 0x74, 0x18, 0xC7, 0x44, 0x24, 0x60, 0x00, 0x00, 0x00, 0x00, 0x45, 0x31,
    0xC0, 0x45, 0x31, 0xF6, 0x31, 0xED, 0x45, 0x31, 0xFF, 0xE9, 0xF1, 0x00, 0x00, 0x00, 0x49, 0x8B,
    0x44, 0x24, 0x08, 0x49, 0x3B, 0x84, 0x24, 0xB8, 0x00, 0x00, 0x00, 0x74, 0x10, 0x48, 0x8D, 0x50,
    0x01, 0x49, 0x89, 0x54, 0x24, 0x08, 0x0F, 0xB6, 0x00, 0x31, 0xDB, 0xEB, 0x18, 0x4C, 0x89, 0xE7,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xF2, 0x4C, 0x89, 0xE7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41,
    0xBD, 0x01, 0x00, 0x00, 0x00, 0x83, 0xF8, 0x30, 0x75, 0x21, 0x49, 0x8B, 0x44, 0x24, 0x08, 0x48,
    0x83, 0xEB, 0x01, 0x49, 0x3B, 0x84, 0x24, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xDA, 0x48, 0x8D, 0x48,
    0x01, 0x49, 0x89, 0x4C, 0x24, 0x08, 0x0F, 0xB6, 0x00, 0xEB, 0xD4, 0xBE, 0x01, 0x00, 0x00, 0x00,
    0xEB, 0x84, 0x83, 0xF8, 0x2E, 0x0F, 0x84, 0x95, 0x00, 0x00, 0x00, 0x49, 0x83, 0xC6, 0x01, 0x41,
    0x81, 0xFF, 0xFC, 0x07, 0x00, 0x00, 0x7F, 0x49, 0x83, 0xF8, 0x30, 0x49, 0x63, 0xC7, 0x45, 0x0F,
    0x45, 0xC6, 0x85, 0xED, 0x74, 0x2A, 0x8B, 0x4C, 0x84, 0x60, 0x83, 0xC5, 0x01, 0x41, 0xBD, 0x01,
    0x00, 0x00, 0x00, 0x8D, 0x0C, 0x89, 0x8D, 0x0C, 0x4F, 0x89, 0x4C, 0x84, 0x60, 0x83, 0xFD, 0x09,
    0x75, 0x32, 0x41, 0x83, 0xC7, 0x01, 0x41, 0xBD, 0x01, 0x00, 0x00, 0x00, 0x31, 0xED, 0xEB, 0x24,
    0x89, 0x7C, 0x84, 0x60, 0x41, 0xBD, 0x01, 0x00, 0x00, 0x00, 0xBD, 0x01, 0x00, 0x00, 0x00, 0xEB,
    0x13, 0x83, 0xF8, 0x30, 0x74, 0x0E, 0x83, 0x8C, 0x24, 0x50, 0x20, 0x00, 0x00, 0x01, 0x41, 0xB8,
    0xDC, 0x47, 0x00, 0x00, 0x49, 0x8B, 0x44, 0x24, 0x08, 0x49, 0x3B, 0x84, 0x24, 0xB8, 0x00, 0x00,
    0x00, 0x74, 0x2F, 0x48, 0x8D, 0x78, 0x01, 0x49, 0x89, 0x7C, 0x24, 0x08, 0x0F, 0xB6, 0x00, 0x8D,
    0x78, 0xD0, 0x83, 0xFF, 0x09, 0x0F, 0x86, 0x67, 0xFF, 0xFF, 0xFF, 0x83, 0xF8, 0x2E, 0x75, 0x2C,
    0x85, 0xF6, 0x0F, 0x85, 0xD0, 0x09, 0x00, 0x00, 0x4C, 0x89, 0xF3, 0xBE, 0x01, 0x00, 0x00, 0x00,
    0xEB, 0xC2, 0x4C, 0x89, 0xE7, 0x89, 0x74, 0x24, 0x10, 0x44, 0x89, 0x04, 0x24, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x8B, 0x74, 0x24, 0x10, 0x44, 0x8B, 0x04, 0x24, 0xEB, 0xC3, 0x85, 0xF6, 0x49, 0x0F,
    0x44, 0xDE, 0x45, 0x85, 0xED, 0x0F, 0x84, 0xAA, 0x01, 0x00, 0x00, 0x89, 0xC1, 0x83, 0xC9, 0x20,
    0x83, 0xF9, 0x65, 0x0F, 0x84, 0x61, 0x01, 0x00, 0x00, 0x85, 0xC0, 0x78, 0x11, 0x49, 0x83, 0xBC,
    0x24, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x06, 0x49, 0x83, 0x6C, 0x24, 0x08, 0x01, 0x8B, 0x44,
    0x24, 0x60, 0x85, 0xC0, 0x0F, 0x84, 0x9C, 0x01, 0x00, 0x00, 0x49, 0x39, 0xDE, 0x75, 0x21, 0x49,
    0x83, 0xFE, 0x09, 0x7F, 0x1B, 0x8B, 0x7C, 0x24, 0x58, 0x83, 0xFF, 0x1E, 0x0F, 0x8F, 0xA1, 0x02,
    0x00, 0x00, 0x89, 0xC6, 0x89, 0xF9, 0xD3, 0xEE, 0x85, 0xF6, 0x0F, 0x84, 0x93, 0x02, 0x00, 0x00,
    0x8B, 0x4C, 0x24, 0x20, 0x89, 0xC8, 0xC1, 0xE8, 0x1F, 0x01, 0xC8, 0xD1, 0xF8, 0xF7, 0xD8, 0x48,
    0x98, 0x48, 0x39, 0xD8, 0x0F, 0x8C, 0x88, 0x01, 0x00, 0x00, 0x89, 0xC8, 0x83, 0xC0, 0x80, 0x48,
    0x98, 0x48, 0x39, 0xD8, 0x0F, 0x8F, 0x93, 0x01, 0x00, 0x00, 0x85, 0xED, 0x74, 0x59, 0x83, 0xFD,
    0x08, 0x7F, 0x50, 0x49, 0x63, 0xCF, 0x8B, 0x44, 0x8C, 0x60, 0x0F, 0x84, 0x98, 0x01, 0x00, 0x00,
    0x83, 0xFD, 0x07, 0x0F, 0x84, 0x9D, 0x01, 0x00, 0x00, 0x83, 0xFD, 0x06, 0x0F, 0x84, 0xA0, 0x01,
    0x00, 0x00, 0x83, 0xFD, 0x05, 0x0F, 0x84, 0xA6, 0x01, 0x00, 0x00, 0x83, 0xFD, 0x04, 0x0F, 0x84,
    0xAC, 0x01, 0x00, 0x00, 0x8D, 0x75, 0x06, 0x83, 0xFD, 0x03, 0x0F, 0x84, 0xAF, 0x01, 0x00, 0x00,
    0x83, 0xFE, 0x07, 0x0F, 0x85, 0xB5, 0x01, 0x00, 0x00, 0x69, 0xC0, 0x00, 0xE1, 0xF5, 0x05, 0x89,
    0x44, 0x8C, 0x60, 0x41, 0x83, 0xC7, 0x01, 0xB8, 0x08, 0x00, 0x00, 0x00, 0x41, 0x89, 0xDA, 0x39,
    0xC3, 0x0F, 0x4E, 0xC3, 0x41, 0x39, 0xC0, 0x7F, 0x09, 0x83, 0xFB, 0x11, 0x0F, 0x8E, 0x9B, 0x01,
    0x00, 0x00, 0x4D, 0x63, 0xFF, 0x48, 0x8D, 0x7C, 0x24, 0x60, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x4C, 0x89, 0xFE, 0x4D, 0x8D, 0x7F, 0xFF, 0x44, 0x8B, 0x4C, 0xB7, 0xFC, 0x45, 0x85, 0xC9, 0x74,
    0xEF, 0x4D, 0x63, 0xE2, 0x44, 0x89, 0xD0, 0x41, 0x89, 0xF5, 0x4D, 0x69, 0xE4, 0x39, 0x8E, 0xE3,
    0x38, 0xC1, 0xF8, 0x1F, 0x49, 0xC1, 0xFC, 0x21, 0x41, 0x29, 0xC4, 0x43, 0x8D, 0x04, 0xE4, 0x45,
    0x89, 0xD4, 0x41, 0x29, 0xC4, 0x0F, 0x84, 0x68, 0x02, 0x00, 0x00, 0x45, 0x85, 0xD2, 0x41, 0x8D,
    0x44, 0x24, 0x09, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x44, 0x0F, 0x48, 0xE0, 0xB8, 0x08,
    0x00, 0x00, 0x00, 0x45, 0x31, 0xC0, 0x45, 0x31, 0xFF, 0x45, 0x31, 0xC9, 0x44, 0x29, 0xE0, 0x48,
    0x98, 0x44, 0x8B, 0x1C, 0x82, 0xE9, 0xDE, 0x01, 0x00, 0x00, 0x8B, 0x74, 0x24, 0x30, 0x4C, 0x89,
    0xE7, 0x44, 0x89, 0x04, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x44, 0x8B, 0x04, 0x24, 0x48, 0xB9,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x48, 0x39, 0xC8, 0x74, 0x08, 0x48, 0x01, 0xC3,
    0xE9, 0x89, 0xFE, 0xFF, 0xFF, 0x44, 0x8B, 0x54, 0x24, 0x30, 0x45, 0x85, 0xD2, 0x0F, 0x85, 0x6A,
    0xFE, 0xFF, 0xFF, 0xEB, 0x13, 0x85, 0xC0, 0x0F, 0x89, 0xF4, 0x07, 0x00, 0x00, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xC7, 0x00, 0x16, 0x00, 0x00, 0x00, 0x31, 0xF6, 0x4C, 0x89, 0xE7, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xD9, 0xEE, 0xEB, 0x1A, 0x66, 0x0F, 0xEF, 0xC9, 0x66, 0x0F, 0xEF, 0xC0, 0xF2, 0x0F,
    0x2A, 0x4C, 0x24, 0x54, 0xF2, 0x0F, 0x59, 0xC8, 0xF2, 0x0F, 0x11, 0x0C, 0x24, 0xDD, 0x04, 0x24,
    0x48, 0x81, 0xC4, 0x68, 0x20, 0x00, 0x00, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41,
    0x5F, 0xC3, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xDB, 0x44, 0x24, 0x54, 0xC7, 0x00, 0x22, 0x00, 0x00,
    0x00, 0xDB, 0x2D, 0x29, 0x66, 0x00, 0x00, 0xDC, 0xC9, 0xDE, 0xC9, 0xEB, 0xD3, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xDB, 0x44, 0x24, 0x54, 0xC7, 0x00, 0x22, 0x00, 0x00, 0x00, 0xDB, 0x2D, 0x1E, 0x66,
    0x00, 0x00, 0xDC, 0xC9, 0xDE, 0xC9, 0xEB, 0xB8, 0x8D, 0x04, 0x80, 0x01, 0xC0, 0x89, 0x44, 0x8C,
    0x60, 0xE9, 0x9D, 0xFE, 0xFF, 0xFF, 0x6B, 0xC0, 0x64, 0x89, 0x44, 0x8C, 0x60, 0xE9, 0x91, 0xFE]

noncomputable def bytes1 : List UInt8 :=
  [0xFF, 0xFF, 0x69, 0xC0, 0xE8, 0x03, 0x00, 0x00, 0x89, 0x44, 0x8C, 0x60, 0xE9, 0x82, 0xFE, 0xFF,
    0xFF, 0x69, 0xC0, 0x10, 0x27, 0x00, 0x00, 0x89, 0x44, 0x8C, 0x60, 0xE9, 0x73, 0xFE, 0xFF, 0xFF,
    0x69, 0xC0, 0xA0, 0x86, 0x01, 0x00, 0x89, 0x44, 0x8C, 0x60, 0xE9, 0x64, 0xFE, 0xFF, 0xFF, 0x69,
    0xC0, 0x40, 0x42, 0x0F, 0x00, 0x89, 0x44, 0x8C, 0x60, 0xE9, 0x55, 0xFE, 0xFF, 0xFF, 0x69, 0xC0,
    0x80, 0x96, 0x98, 0x00, 0x89, 0x44, 0x8C, 0x60, 0xE9, 0x46, 0xFE, 0xFF, 0xFF, 0x8B, 0x44, 0x24,
    0x60, 0x83, 0xFB, 0x09, 0x74, 0x4D, 0x83, 0xFB, 0x08, 0x7E, 0x5A, 0x8D, 0x53, 0xF7, 0x8B, 0x5C,
    0x24, 0x58, 0x8D, 0x0C, 0x95, 0x00, 0x00, 0x00, 0x00, 0x29, 0xCA, 0x8D, 0x0C, 0x1A, 0x83, 0xF9,
    0x1E, 0x7F, 0x0C, 0x89, 0xC2, 0xD3, 0xEA, 0x85, 0xD2, 0x0F, 0x85, 0x33, 0xFE, 0xFF, 0xFF, 0x48,
    0x89, 0x04, 0x24, 0xDB, 0x44, 0x24, 0x54, 0x41, 0x8D, 0x42, 0xF6, 0x48, 0x8D, 0x15, 0x4E, 0x75,
    0x00, 0x00, 0x48, 0x98, 0xDF, 0x2C, 0x24, 0xDE, 0xC9, 0xDB, 0x04, 0x82, 0xDE, 0xC9, 0xE9, 0xFD,
    0xFE, 0xFF, 0xFF, 0xDB, 0x44, 0x24, 0x54, 0x48, 0x89, 0x04, 0x24, 0xDF, 0x2C, 0x24, 0xDE, 0xC9,
    0xE9, 0xEB, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0x04, 0x24, 0xDB, 0x44, 0x24, 0x54, 0xB8, 0x08, 0x00,
    0x00, 0x00, 0x48, 0x8D, 0x15, 0x17, 0x75, 0x00, 0x00, 0x29, 0xD8, 0xDF, 0x2C, 0x24, 0x48, 0x98,
    0xDE, 0xC9, 0xDB, 0x04, 0x82, 0xDE, 0xF9, 0xE9, 0xC4, 0xFE, 0xFF, 0xFF, 0x66, 0x66, 0x2E, 0x0F,
    0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x00,
    0x41, 0x83, 0xC1, 0x01, 0x48, 0x83, 0xC7, 0x04, 0x45, 0x39, 0xE9, 0x74, 0x3B, 0x8B, 0x07, 0x31,
    0xD2, 0x41, 0xF7, 0xF3, 0x42, 0x8D, 0x0C, 0x00, 0x41, 0x89, 0xD6, 0xB8, 0x00, 0xCA, 0x9A, 0x3B,
    0x31, 0xD2, 0x41, 0xF7, 0xFB, 0x89, 0x0F, 0x41, 0x0F, 0xAF, 0xC6, 0x41, 0x89, 0xC0, 0x45, 0x39,
    0xF9, 0x75, 0xCD, 0x85, 0xC9, 0x75, 0xC9, 0x41, 0x83, 0xC7, 0x01, 0x41, 0x83, 0xEA, 0x09, 0x41,
    0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00, 0xEB, 0xB8, 0x45, 0x85, 0xC0, 0x74, 0x0C, 0x48, 0x63, 0xC6,
    0x44, 0x8D, 0x6E, 0x01, 0x44, 0x89, 0x44, 0x84, 0x60, 0x45, 0x29, 0xE2, 0x45, 0x89, 0xFC, 0x41,
    0x83, 0xC2, 0x09, 0x49, 0xBB, 0x53, 0x5A, 0x9B, 0xA0, 0x2F, 0xB8, 0x44, 0x00, 0x31, 0xED, 0xE9,
    0xBA, 0x00, 0x00, 0x00, 0x44, 0x89, 0xCA, 0x89, 0x74, 0x8C, 0x60, 0x81, 0xE2, 0xFF, 0x07, 0x00,
    0x00, 0x39, 0xFA, 0x74, 0x45, 0x44, 0x39, 0xE7, 0x74, 0x61, 0x83, 0xEF, 0x01, 0x81, 0xE7, 0xFF,
    0x07, 0x00, 0x00, 0x48, 0x63, 0xCF, 0x8B, 0x74, 0x8C, 0x60, 0x48, 0xC1, 0xE6, 0x1D, 0x48, 0x01,
    0xC6, 0x31, 0xC0, 0x48, 0x81, 0xFE, 0x00, 0xCA, 0x9A, 0x3B, 0x76, 0xC8, 0x48, 0x89, 0xF2, 0x48,
    0xC1, 0xEA, 0x09, 0x48, 0x89, 0xD0, 0x49, 0xF7, 0xE3, 0x48, 0xC1, 0xEA, 0x0B, 0x89, 0xD0, 0x48,
    0x69, 0xD2, 0x00, 0xCA, 0x9A, 0x3B, 0x29, 0xD6, 0xEB, 0xAA, 0x44, 0x39, 0xE7, 0x74, 0x1C, 0x8D,
    0x4F, 0xFF, 0x81, 0xE1, 0xFF, 0x07, 0x00, 0x00, 0x85, 0xF6, 0x75, 0x0B, 0x41, 0x89, 0xFD, 0x44,
    0x8D, 0x4A, 0xFF, 0x89, 0xCF, 0xEB, 0xAC, 0x89, 0xCF, 0xEB, 0xA8, 0x85, 0xC0, 0x75, 0x24, 0x41,
    0x83, 0xFA, 0x1A, 0x7E, 0x0E, 0x49, 0x63, 0xC4, 0x83, 0x7C, 0x84, 0x60, 0x11, 0x77, 0x3B, 0x45,
    0x8D, 0x4D, 0xFF, 0x44, 0x89, 0xCF, 0x83, 0xED, 0x1D, 0x31, 0xC0, 0x81, 0xE7, 0xFF, 0x07, 0x00,
    0x00, 0xEB, 0x80, 0x41, 0x83, 0xEC, 0x01, 0x41, 0x83, 0xC2, 0x09, 0x41, 0x81, 0xE4, 0xFF, 0x07,
    0x00, 0x00, 0x45, 0x39, 0xE5, 0x74, 0x1D, 0x49, 0x63, 0xD4, 0x89, 0x44, 0x94, 0x60, 0x41, 0x83,
    0xFA, 0x1A, 0x7E, 0xCB, 0x41, 0x83, 0xFA, 0x1B, 0x74, 0xBB, 0x45, 0x8D, 0x7C, 0x24, 0x01, 0xE9,
    0xE4, 0x02, 0x00, 0x00, 0x8D, 0x4A, 0xFF, 0x48, 0x63, 0xFA, 0x41, 0x89, 0xD5, 0x81, 0xE1, 0xFF,
    0x07, 0x00, 0x00, 0x8B, 0x74, 0x8C, 0x60, 0x0B, 0x74, 0xBC, 0x60, 0x89, 0x74, 0x8C, 0x60, 0xEB,
    0xC6, 0x45, 0x39, 0xEC, 0x0F, 0x84, 0xDA, 0x01, 0x00, 0x00, 0x49, 0x63, 0xC4, 0x41, 0x81, 0xE7,
    0xFF, 0x07, 0x00, 0x00, 0x8B, 0x44, 0x84, 0x60, 0x48, 0x89, 0x04, 0x24, 0xDF, 0x2C, 0x24, 0xD9,
    0xEE, 0xDE, 0xC1, 0x45, 0x39, 0xEF, 0x0F, 0x84, 0xD5, 0x01, 0x00, 0x00, 0x42, 0x8B, 0x44, 0xBC,
    0x60, 0xD8, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x24, 0xDF, 0x2C, 0x24, 0x41, 0x8D,
    0x44, 0x24, 0x02, 0x25, 0xFF, 0x07, 0x00, 0x00, 0xDE, 0xC1, 0x44, 0x39, 0xE8, 0x0F, 0x84, 0xCC,
    0x01, 0x00, 0x00, 0x8B, 0x44, 0x84, 0x60, 0xD8, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x44, 0x8D, 0x7D,
    0x40, 0x45, 0x89, 0xFE, 0x8B, 0x4C, 0x24, 0x58, 0x48, 0x89, 0x04, 0x24, 0xDF, 0x2C, 0x24, 0x8B,
    0x44, 0x24, 0x20, 0xDE, 0xC1, 0xDB, 0x44, 0x24, 0x54, 0x41, 0x29, 0xC6, 0xDE, 0xC9, 0x41, 0x39,
    0xCE, 0x0F, 0x8C, 0xD4, 0x02, 0x00, 0x00, 0xC7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00, 0x83, 0xF9,
    0x3F, 0x0F, 0x8F, 0xF0, 0x02, 0x00, 0x00, 0xB8, 0x40, 0x00, 0x00, 0x00, 0xBF, 0x7F, 0x00, 0x00,
    0x00, 0x29, 0xC8, 0x29, 0xCF, 0x89, 0xC3, 0xF2, 0x0F, 0x10, 0x05, 0x00, 0x00, 0x00, 0x00, 0x89,
    0x4C, 0x24, 0x5C, 0xDB, 0x7C, 0x24, 0x30, 0xE8, 0x44, 0x16, 0x00, 0x00, 0xDB, 0x6C, 0x24, 0x30,
    0x48, 0x83, 0xEC, 0x20, 0xF2, 0x0F, 0x11, 0x44, 0x24, 0x30, 0xD9, 0xC0, 0xDB, 0x7C, 0x24, 0x10,
    0xDB, 0x7C, 0x24, 0x60, 0xDD, 0x44, 0x24, 0x30, 0xDB, 0x3C, 0x24, 0xE8, 0x6C, 0x15, 0x00, 0x00,
    0xF2, 0x0F, 0x10, 0x05, 0x00, 0x00, 0x00, 0x00, 0x89, 0xDF, 0xDB, 0x7C, 0x24, 0x50, 0x48, 0x83,
    0xC4, 0x20, 0xE8, 0x09, 0x16, 0x00, 0x00, 0xF2, 0x0F, 0x11, 0x44, 0x24, 0x10, 0xDD, 0x44, 0x24,
    0x10, 0x48, 0x83, 0xEC, 0x20, 0xDB, 0x7C, 0x24, 0x10, 0xDB, 0x6C, 0x24, 0x60, 0xD9, 0xC0, 0xDB,
    0x3C, 0x24, 0xDB, 0x7C, 0x24, 0x30, 0xE8, 0xFA, 0x16, 0x00, 0x00, 0xD9, 0xC0, 0xDB, 0x6C, 0x24,
    0x30, 0xDE, 0xE2, 0xDB, 0x6C, 0x24, 0x50, 0x8B, 0x4C, 0x24, 0x7C, 0x48, 0x83, 0xC4, 0x20, 0xDC,
    0xC2, 0x41, 0x8D, 0x44, 0x24, 0x03, 0x25, 0xFF, 0x07, 0x00, 0x00, 0x44, 0x39, 0xE8, 0x74, 0x5A,
    0x8B, 0x44, 0x84, 0x60, 0x3D, 0xFF, 0x64, 0xCD, 0x1D, 0x0F, 0x87, 0x41, 0x02, 0x00, 0x00, 0x85,
    0xC0, 0x75, 0x13, 0x41, 0x8D, 0x44, 0x24, 0x04, 0x25, 0xFF, 0x07, 0x00, 0x00, 0x44, 0x39, 0xE8,
    0x74, 0x24, 0xD9, 0xC9, 0xEB, 0x02, 0xD9, 0xC9, 0x66, 0x0F, 0xEF, 0xC0, 0xF2, 0x0F, 0x2A, 0x44,
    0x24, 0x54, 0xF2, 0x0F, 0x59, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x11, 0x44, 0x24, 0x10,
    0xDC, 0x44, 0x24, 0x10, 0xEB, 0x02, 0xD9, 0xC9, 0xB8, 0x40, 0x00, 0x00, 0x00, 0x29, 0xC8, 0x83,
    0xF8, 0x01, 0x0F, 0x8F, 0x4E, 0x02, 0x00, 0x00, 0xEB, 0x0E, 0xD9, 0xC9, 0xEB, 0x0A, 0xD9, 0xC9]

noncomputable def bytes2 : List UInt8 :=
  [0xD9, 0xCA, 0xEB, 0x04, 0xD9, 0xC9, 0xD9, 0xCA, 0x8B, 0x5C, 0x24, 0x20, 0x8B, 0x44, 0x24, 0x58,
    0xDC, 0xC2, 0xD9, 0xCA, 0xF7, 0xDB, 0x29, 0xC3, 0xDE, 0xE1, 0x44, 0x89, 0xF8, 0x8D, 0x7B, 0xFF,
    0x25, 0xFF, 0xFF, 0xFF, 0x7F, 0x39, 0xC7, 0x0F, 0x8E, 0x76, 0x02, 0x00, 0x00, 0xDD, 0xD9, 0x48,
    0x83, 0xEC, 0x10, 0x89, 0xEF, 0xDB, 0x3C, 0x24, 0xE8, 0xAE, 0x15, 0x00, 0x00, 0x58, 0x5A, 0xE9,
    0x5C, 0xFB, 0xFF, 0xFF, 0x45, 0x89, 0xFD, 0x41, 0x81, 0xE5, 0xFF, 0x07, 0x00, 0x00, 0x41, 0x8D,
    0x45, 0xFF, 0x48, 0x98, 0xC7, 0x44, 0x84, 0x60, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x09, 0xFE, 0xFF,
    0xFF, 0x41, 0x83, 0xC5, 0x01, 0x41, 0x81, 0xE5, 0xFF, 0x07, 0x00, 0x00, 0x41, 0x8D, 0x45, 0xFF,
    0x48, 0x98, 0xC7, 0x44, 0x84, 0x60, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x0D, 0xFE, 0xFF, 0xFF, 0x41,
    0x83, 0xC5, 0x01, 0x41, 0x81, 0xE5, 0xFF, 0x07, 0x00, 0x00, 0x41, 0x8D, 0x55, 0xFF, 0x48, 0x63,
    0xD2, 0xC7, 0x44, 0x94, 0x60, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x15, 0xFE, 0xFF, 0xFF, 0x41, 0xBE,
    0x65, 0xCD, 0x1D, 0x00, 0x41, 0xBB, 0xFF, 0x01, 0x00, 0x00, 0xB9, 0x09, 0x00, 0x00, 0x00, 0xE9,
    0xE7, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90,
    0x83, 0xC0, 0x01, 0x25, 0xFF, 0x07, 0x00, 0x00, 0x44, 0x39, 0xE8, 0x74, 0x39, 0x48, 0x63, 0xF8,
    0x8B, 0x54, 0xBC, 0x60, 0x89, 0xD6, 0x44, 0x21, 0xDA, 0x41, 0x0F, 0xAF, 0xD6, 0xD3, 0xEE, 0x44,
    0x01, 0xCE, 0x89, 0x74, 0xBC, 0x60, 0x41, 0x89, 0xD1, 0x44, 0x39, 0xE0, 0x75, 0xD2, 0x85, 0xF6,
    0x75, 0xCE, 0x41, 0x81, 0xE7, 0xFF, 0x07, 0x00, 0x00, 0x41, 0x83, 0xEA, 0x09, 0x45, 0x89, 0xFC,
    0x45, 0x8D, 0x7F, 0x01, 0xEB, 0xBA, 0x45, 0x85, 0xC9, 0x74, 0x1D, 0x41, 0x8D, 0x45, 0x01, 0x25,
    0xFF, 0x07, 0x00, 0x00, 0x44, 0x39, 0xE0, 0x0F, 0x84, 0x8B, 0x00, 0x00, 0x00, 0x4D, 0x63, 0xED,
    0x46, 0x89, 0x4C, 0xAC, 0x60, 0x41, 0x89, 0xC5, 0x45, 0x39, 0xEC, 0x74, 0x49, 0x49, 0x63, 0xC4,
    0x8B, 0x44, 0x84, 0x60, 0x83, 0xF8, 0x11, 0x76, 0x3D, 0x83, 0xF8, 0x12, 0x75, 0x42, 0x44, 0x89,
    0xF8, 0x25, 0xFF, 0x07, 0x00, 0x00, 0x41, 0x39, 0xC5, 0x74, 0x2B, 0x8B, 0x44, 0x84, 0x60, 0x3D,
    0x08, 0xC6, 0xA0, 0x1A, 0x76, 0x20, 0x3D, 0x09, 0xC6, 0xA0, 0x1A, 0x75, 0x23, 0x41, 0x8D, 0x44,
    0x24, 0x02, 0x25, 0xFF, 0x07, 0x00, 0x00, 0x41, 0x39, 0xC5, 0x74, 0x0A, 0x81, 0x7C, 0x84, 0x60,
    0xFF, 0xE5, 0x4A, 0x2A, 0x77, 0x0A, 0x41, 0x83, 0xFA, 0x1B, 0x0F, 0x84, 0xE1, 0xFC, 0xFF, 0xFF,
    0x41, 0x83, 0xFA, 0x24, 0x0F, 0x8F, 0x14, 0xFF, 0xFF, 0xFF, 0x41, 0xBE, 0x00, 0x65, 0xCD, 0x1D,
    0x41, 0xBB, 0x01, 0x00, 0x00, 0x00, 0xB9, 0x01, 0x00, 0x00, 0x00, 0x01, 0xCD, 0x44, 0x89, 0xE0,
    0x45, 0x31, 0xC9, 0xE9, 0x20, 0xFF, 0xFF, 0xFF, 0x41, 0x8D, 0x45, 0xFF, 0x25, 0xFF, 0x07, 0x00,
    0x00, 0x83, 0x4C, 0x84, 0x60, 0x01, 0xE9, 0x6D, 0xFF, 0xFF, 0xFF, 0x45, 0x85, 0xF6, 0x78, 0x0F,
    0xC7, 0x04, 0x24, 0x01, 0x00, 0x00, 0x00, 0x44, 0x89, 0xF1, 0xE9, 0x1F, 0xFD, 0xFF, 0xFF, 0xC7,
    0x04, 0x24, 0x01, 0x00, 0x00, 0x00, 0xBB, 0x40, 0x00, 0x00, 0x00, 0xBF, 0x7F, 0x00, 0x00, 0x00,
    0x31, 0xC9, 0xE9, 0x20, 0xFD, 0xFF, 0xFF, 0xD9, 0xEE, 0xD9, 0xC0, 0xE9, 0xA1, 0xFD, 0xFF, 0xFF,
    0x66, 0x0F, 0xEF, 0xC0, 0xF2, 0x0F, 0x2A, 0x44, 0x24, 0x54, 0x3D, 0x00, 0x65, 0xCD, 0x1D, 0x74,
    0x1D, 0xD9, 0xC9, 0xEB, 0x02, 0xD9, 0xC9, 0xF2, 0x0F, 0x59, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF2,
    0x0F, 0x11, 0x44, 0x24, 0x10, 0xDC, 0x44, 0x24, 0x10, 0xE9, 0xCA, 0xFD, 0xFF, 0xFF, 0x41, 0x8D,
    0x44, 0x24, 0x04, 0x25, 0xFF, 0x07, 0x00, 0x00, 0x44, 0x39, 0xE8, 0x75, 0xD8, 0xD9, 0xC9, 0xF2,
    0x0F, 0x59, 0x05, 0xC9, 0x60, 0x00, 0x00, 0xF2, 0x0F, 0x11, 0x44, 0x24, 0x10, 0xDC, 0x44, 0x24,
    0x10, 0xE9, 0xA2, 0xFD, 0xFF, 0xFF, 0xD9, 0xC9, 0xDB, 0x7C, 0x24, 0x40, 0xD9, 0xC9, 0x48, 0x83,
    0xEC, 0x20, 0x89, 0x4C, 0x24, 0x74, 0xDB, 0x7C, 0x24, 0x50, 0xD9, 0xE8, 0xDB, 0x7C, 0x24, 0x10,
    0xD9, 0xC0, 0xDB, 0x3C, 0x24, 0xDB, 0x7C, 0x24, 0x30, 0xE8, 0x07, 0x14, 0x00, 0x00, 0x48, 0x83,
    0xC4, 0x20, 0x8B, 0x4C, 0x24, 0x54, 0xD9, 0xEE, 0xD9, 0xC9, 0xDF, 0xE9, 0xDD, 0xD8, 0xDB, 0x6C,
    0x24, 0x10, 0xDB, 0x6C, 0x24, 0x30, 0xDB, 0x6C, 0x24, 0x40, 0x0F, 0x8A, 0x6E, 0xFD, 0xFF, 0xFF,
    0x0F, 0x85, 0x6E, 0xFD, 0xFF, 0xFF, 0xD9, 0xE8, 0xDE, 0xC3, 0xD9, 0xC9, 0xD9, 0xCA, 0xE9, 0x65,
    0xFD, 0xFF, 0xFF, 0xD9, 0xC9, 0xDB, 0x7C, 0x24, 0x20, 0x48, 0x83, 0xEC, 0x10, 0x83, 0xC3, 0x03,
    0x89, 0x4C, 0x24, 0x64, 0xD9, 0xC0, 0xDB, 0x3C, 0x24, 0xDB, 0x7C, 0x24, 0x20, 0xE8, 0xAC, 0x13,
    0x00, 0x00, 0x5F, 0x41, 0x58, 0xD9, 0x05, 0x00, 0x00, 0x00, 0x00, 0xD9, 0xC9, 0x8B, 0x4C, 0x24,
    0x54, 0xDF, 0xF1, 0xDD, 0xD8, 0xDB, 0x6C, 0x24, 0x10, 0xDB, 0x6C, 0x24, 0x20, 0x73, 0x47, 0x44,
    0x8D, 0x7D, 0x3F, 0x44, 0x39, 0xFB, 0x7E, 0x26, 0xD9, 0xEE, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xDF,
    0xE9, 0xDD, 0xD8, 0x0F, 0x9A, 0xC0, 0x0F, 0x45, 0xC2, 0x84, 0xC0, 0x0F, 0x84, 0x2E, 0xFD, 0xFF,
    0xFF, 0x8B, 0x0C, 0x24, 0x85, 0xC9, 0x0F, 0x84, 0x23, 0xFD, 0xFF, 0xFF, 0xEB, 0x02, 0xDD, 0xD8,
    0xDB, 0x3C, 0x24, 0xE8, 0xB9, 0xF2, 0xFF, 0xFF, 0xDB, 0x2C, 0x24, 0xC7, 0x00, 0x22, 0x00, 0x00,
    0x00, 0xE9, 0x09, 0xFD, 0xFF, 0xFF, 0xD9, 0xC9, 0x8B, 0x34, 0x24, 0xD8, 0x0D, 0x33, 0x5F, 0x00,
    0x00, 0x83, 0xC5, 0x01, 0x85, 0xF6, 0x74, 0x09, 0x44, 0x39, 0xF1, 0x75, 0x10, 0xDD, 0xD9, 0xEB,
    0x02, 0xDD, 0xD9, 0x41, 0x39, 0xDF, 0x7D, 0xC8, 0xE9, 0xE2, 0xFC, 0xFF, 0xFF, 0xD9, 0xC9, 0xC7,
    0x04, 0x24, 0x01, 0x00, 0x00, 0x00, 0xEB, 0x8B, 0x45, 0x85, 0xED, 0x0F, 0x85, 0x6C, 0xF6, 0xFF,
    0xFF, 0x49, 0x83, 0xBC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x88, 0xFD, 0xF7, 0xFF, 0xFF,
    0x49, 0x83, 0x6C, 0x24, 0x08, 0x01, 0xE9, 0xF2, 0xF7, 0xFF, 0xFF]

noncomputable def instrs0 : List (Nat × Nat) :=
  [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 2), (0x8, 3), (0xb, 2), (0xd, 3), (0x10, 1), (0x11, 1),
    (0x12, 7), (0x19, 4), (0x1d, 4), (0x21, 5), (0x26, 5), (0x2b, 2), (0x2d, 3), (0x30, 5),
    (0x35, 6), (0x3b, 3), (0x3e, 2), (0x40, 5), (0x45, 8), (0x4d, 2), (0x4f, 4), (0x53, 5),
    (0x58, 3), (0x5b, 2), (0x5d, 2), (0x5f, 2), (0x61, 3), (0x64, 2), (0x66, 8), (0x6e, 3),
    (0x71, 3), (0x74, 2), (0x76, 3), (0x79, 5), (0x7e, 5), (0x83, 8), (0x8b, 2), (0x8d, 4),
    (0x91, 5), (0x96, 3), (0x99, 2), (0x9b, 2), (0x9d, 3), (0xa0, 5), (0xa5, 2), (0xa7, 3),
    (0xaa, 5), (0xaf, 6), (0xb5, 3), (0xb8, 2), (0xba, 5), (0xbf, 4), (0xc3, 8), (0xcb, 2),
    (0xcd, 4), (0xd1, 5), (0xd6, 3), (0xd9, 2), (0xdb, 5), (0xe0, 2), (0xe2, 3), (0xe5, 6),
    (0xeb, 4), (0xef, 7), (0xf6, 2), (0xf8, 3), (0xfb, 3), (0xfe, 4), (0x102, 2), (0x104, 2),
    (0x106, 4), (0x10a, 3), (0x10d, 6), (0x113, 3), (0x116, 3), (0x119, 4), (0x11d, 3), (0x120, 2),
    (0x122, 4), (0x126, 6), (0x12c, 2), (0x12e, 2), (0x130, 4), (0x134, 6), (0x13a, 5), (0x13f, 2),
    (0x141, 3), (0x144, 2), (0x146, 8), (0x14e, 6), (0x154, 5), (0x159, 8), (0x161, 2), (0x163, 4),
    (0x167, 5), (0x16c, 3), (0x16f, 3), (0x172, 3), (0x175, 6), (0x17b, 3), (0x17e, 2), (0x180, 2),
    (0x182, 6), (0x188, 3), (0x18b, 5), (0x190, 2), (0x192, 3), (0x195, 4), (0x199, 4), (0x19d, 5),
    (0x1a2, 4), (0x1a6, 4), (0x1aa, 2), (0x1ac, 2), (0x1ae, 4), (0x1b2, 3), (0x1b5, 6), (0x1bb, 2),
    (0x1bd, 3), (0x1c0, 3), (0x1c3, 6), (0x1c9, 2), (0x1cb, 2), (0x1cd, 9), (0x1d6, 2), (0x1d8, 6),
    (0x1de, 4), (0x1e2, 2), (0x1e4, 6), (0x1ea, 3), (0x1ed, 2), (0x1ef, 4), (0x1f3, 2), (0x1f5, 4),
    (0x1f9, 3), (0x1fc, 6), (0x202, 2), (0x204, 2), (0x206, 2), (0x208, 2), (0x20a, 6), (0x210, 4),
    (0x214, 2), (0x216, 3), (0x219, 2), (0x21b, 2), (0x21d, 2), (0x21f, 2), (0x221, 3), (0x224, 6),
    (0x22a, 2), (0x22c, 3), (0x22f, 2), (0x231, 3), (0x234, 6), (0x23a, 2), (0x23c, 2), (0x23e, 3),
    (0x241, 2), (0x243, 3), (0x246, 4), (0x24a, 6), (0x250, 3), (0x253, 6), (0x259, 3), (0x25c, 6),
    (0x262, 3), (0x265, 6), (0x26b, 3), (0x26e, 6), (0x274, 3), (0x277, 3), (0x27a, 6), (0x280, 3),
    (0x283, 6), (0x289, 6), (0x28f, 4), (0x293, 4), (0x297, 5), (0x29c, 3), (0x29f, 2), (0x2a1, 3),
    (0x2a4, 3), (0x2a7, 2), (0x2a9, 3), (0x2ac, 6), (0x2b2, 3), (0x2b5, 5), (0x2ba, 6), (0x2c0, 3),
    (0x2c3, 4), (0x2c7, 5), (0x2cc, 3), (0x2cf, 2), (0x2d1, 3), (0x2d4, 3), (0x2d7, 3), (0x2da, 7),
    (0x2e1, 3), (0x2e4, 4), (0x2e8, 3), (0x2eb, 4), (0x2ef, 3), (0x2f2, 3), (0x2f5, 6), (0x2fb, 3),
    (0x2fe, 5), (0x303, 7), (0x30a, 4), (0x30e, 5), (0x313, 3), (0x316, 3), (0x319, 3), (0x31c, 3),
    (0x31f, 2), (0x321, 4), (0x325, 5), (0x32a, 4), (0x32e, 3), (0x331, 4), (0x335, 5), (0x33a, 4),
    (0x33e, 10), (0x348, 3), (0x34b, 2), (0x34d, 3), (0x350, 5), (0x355, 5), (0x35a, 3), (0x35d, 6),
    (0x363, 2), (0x365, 2), (0x367, 6), (0x36d, 5), (0x372, 6), (0x378, 2), (0x37a, 3), (0x37d, 5),
    (0x382, 2), (0x386, 4), (0x38a, 4), (0x38e, 6), (0x394, 4), (0x398, 5), (0x39d, 3), (0x3a0, 7),
    (0x3a7, 1), (0x3a8, 1), (0x3a9, 2), (0x3ab, 2), (0x3ad, 2), (0x3af, 2), (0x3b1, 1), (0x3b2, 5),
    (0x3b7, 4), (0x3cd, 5), (0x3d2, 4), (0x3e8, 3), (0x3eb, 2), (0x3ed, 4), (0x3f1, 5), (0x3f6, 3),
    (0x3f9, 4), (0x3fd, 5), (0x402, 6), (0x408, 4), (0x40c, 5), (0x411, 6), (0x417, 4), (0x41b, 5),
    (0x420, 6), (0x426, 4), (0x42a, 5), (0x42f, 6), (0x435, 4), (0x439, 5), (0x43e, 6), (0x444, 4),
    (0x448, 5), (0x44d, 4), (0x451, 3), (0x454, 2), (0x456, 3), (0x459, 2), (0x45b, 3), (0x45e, 4),
    (0x462, 7), (0x469, 2), (0x46b, 3), (0x46e, 3), (0x471, 2), (0x473, 2), (0x475, 2), (0x477, 2),
    (0x479, 6), (0x47f, 4), (0x483, 4), (0x4a3, 4), (0x4b5, 4), (0x4b9, 4), (0x500, 4), (0x504, 4),
    (0x508, 3), (0x50b, 2), (0x50d, 2), (0x50f, 2), (0x511, 3), (0x514, 4), (0x518, 3), (0x51b, 5),
    (0x520, 2), (0x522, 3), (0x525, 2), (0x527, 4), (0x52b, 3), (0x52e, 3), (0x531, 2), (0x533, 2),
    (0x535, 2), (0x537, 4), (0x53b, 4), (0x53f, 7), (0x546, 2), (0x548, 3), (0x54b, 2), (0x54d, 3),
    (0x550, 4), (0x554, 5), (0x559, 3), (0x55c, 3), (0x55f, 4), (0x563, 10), (0x56d, 2), (0x56f, 5),
    (0x574, 3), (0x577, 4), (0x57b, 6), (0x581, 2), (0x583, 2), (0x585, 3), (0x588, 2), (0x58a, 3),
    (0x58d, 6), (0x593, 3), (0x596, 4), (0x59a, 4), (0x59e, 3), (0x5a1, 2), (0x5a3, 7), (0x5aa, 2),
    (0x5ac, 3), (0x5af, 4), (0x5b3, 3), (0x5b6, 3), (0x5b9, 4), (0x5bd, 2), (0x5bf, 7), (0x5c6, 2),
    (0x5c8, 2), (0x5ca, 3), (0x5cd, 2), (0x5cf, 3), (0x5d2, 6), (0x5d8, 2), (0x5da, 2), (0x5dc, 3),
    (0x5df, 4), (0x5e3, 2), (0x5e5, 2), (0x5e7, 2), (0x5e9, 2), (0x5eb, 2), (0x5ed, 2), (0x5ef, 4),
    (0x5f3, 2), (0x5f5, 3), (0x5f8, 5), (0x5fd, 2), (0x5ff, 4), (0x603, 3), (0x606, 3), (0x609, 2),
    (0x60b, 6), (0x611, 2), (0x613, 4), (0x617, 4), (0x61b, 7), (0x622, 3), (0x625, 2), (0x627, 3),
    (0x62a, 4), (0x62e, 4), (0x632, 2), (0x634, 4), (0x638, 2), (0x63a, 5), (0x63f, 5), (0x644, 3),
    (0x647, 3), (0x64a, 3), (0x64d, 6), (0x653, 4), (0x657, 4), (0x65b, 4), (0x65f, 2), (0x661, 3),
    (0x664, 6), (0x66a, 3), (0x66d, 7), (0x674, 4), (0x678, 4), (0x67c, 3), (0x68c, 5), (0x691, 6),
    (0x6b3, 4), (0x6b7, 6), (0x6e7, 7), (0x6ee, 3), (0x6f1, 6), (0x6f7, 5), (0x6fc, 5), (0x701, 2),
    (0x703, 2), (0x705, 2), (0x707, 8), (0x70f, 4), (0x713, 4), (0x71c, 4), (0x740, 8), (0x748, 2),
    (0x74a, 4), (0x757, 6), (0x75d, 4), (0x761, 4), (0x765, 4), (0x77b, 2), (0x791, 5), (0x796, 5),
    (0x79b, 3), (0x79e, 2), (0x7a0, 4), (0x7a4, 5), (0x7a9, 6), (0x7af, 2), (0x7b1, 2), (0x7b3, 5),
    (0x7b8, 5), (0x7bd, 3), (0x7c0, 2), (0x7c2, 2), (0x7c6, 2), (0x7c8, 4), (0x7cc, 6), (0x7d2, 8),
    (0x7da, 6), (0x7e0, 4), (0x7e6, 2), (0x7e8, 5), (0x7ed, 2), (0x7ef, 3), (0x7f2, 6), (0x7f8, 2),
    (0x7fa, 2), (0x7fe, 2), (0x804, 2), (0x808, 4), (0x80c, 4), (0x810, 2), (0x82d, 2), (0x82f, 4),
    (0x833, 2), (0x835, 3), (0x83d, 1), (0x83e, 1), (0x83f, 5), (0x844, 3), (0x847, 7), (0x84e, 4),
    (0x852, 2), (0x854, 8), (0x85c, 5), (0x861, 4), (0x865, 7), (0x86c, 4), (0x870, 2), (0x872, 8),
    (0x87a, 5), (0x87f, 4), (0x883, 7), (0x88a, 4), (0x88e, 3), (0x891, 8), (0x899, 5), (0x89e, 6),
    (0x8a4, 6), (0x8aa, 5), (0x8af, 5), (0x8c0, 3), (0x8c3, 5), (0x8c8, 3), (0x8cb, 2), (0x8cd, 3),
    (0x8d0, 4), (0x8d4, 2), (0x8d6, 3), (0x8d9, 4), (0x8dd, 2), (0x8df, 3), (0x8e2, 4)]

noncomputable def instrs1 : List (Nat × Nat) :=
  [(0x8e6, 3), (0x8e9, 3), (0x8ec, 2), (0x8ee, 2), (0x8f0, 2), (0x8f2, 7), (0x8f9, 4), (0x8fd, 3),
    (0x900, 4), (0x904, 2), (0x906, 3), (0x909, 2), (0x90b, 4), (0x90f, 5), (0x914, 3), (0x917, 6),
    (0x91d, 3), (0x920, 5), (0x925, 3), (0x928, 3), (0x92b, 2), (0x92d, 3), (0x930, 4), (0x934, 3),
    (0x937, 2), (0x939, 3), (0x93c, 2), (0x93e, 3), (0x941, 5), (0x946, 3), (0x949, 2), (0x94b, 4),
    (0x94f, 5), (0x954, 2), (0x956, 5), (0x95b, 2), (0x95d, 5), (0x962, 5), (0x967, 3), (0x96a, 2),
    (0x96c, 8), (0x974, 2), (0x976, 4), (0x97a, 6), (0x980, 4), (0x984, 6), (0x98a, 6), (0x990, 6),
    (0x996, 5), (0x99b, 2), (0x99d, 3), (0x9a0, 3), (0x9a3, 5), (0x9a8, 4), (0x9ac, 5), (0x9b1, 5),
    (0x9b6, 5), (0x9bb, 3), (0x9be, 2), (0x9c0, 7), (0x9c7, 3), (0x9ca, 5), (0x9cf, 7), (0x9d6, 5),
    (0x9db, 5), (0x9e0, 2), (0x9e2, 5), (0x9e7, 2), (0x9f0, 4), (0x9f4, 6), (0x9fa, 5), (0x9ff, 2),
    (0xa01, 2), (0xa05, 2), (0xa07, 8), (0xa0f, 6), (0xa15, 4), (0xa1e, 5), (0xa23, 5), (0xa28, 3),
    (0xa2b, 2), (0xa2d, 2), (0xa46, 2), (0xa6e, 4), (0xa72, 4), (0xa76, 2), (0xa90, 6), (0xa96, 2),
    (0xaa3, 2), (0xac2, 1), (0xac3, 2), (0xac5, 6), (0xadf, 4), (0xae3, 3), (0xae6, 2), (0xae8, 2),
    (0xb01, 3), (0xb04, 2), (0xb06, 6), (0xb0c, 2), (0xb0e, 2), (0xb10, 3), (0xb18, 3), (0xb26, 2),
    (0xb38, 3), (0xb3b, 2), (0xb3d, 2), (0xb41, 2), (0xb43, 3), (0xb46, 2), (0xb48, 5), (0xb4d, 2),
    (0xb58, 3), (0xb5b, 6), (0xb61, 9), (0xb6a, 6), (0xb70, 6), (0xb76, 5)]

noncomputable def offsets0 : NatTable :=
  (.node 0x2 (.node 0x6 (.node 0x10 (.node 0x2d (.node 0x66 (.node 0xe2 (.node 0x1d6 (.node 0x3b1
    (.node 0x8e2 .nil .nil) .nil) (.node 0x606 .nil .nil)) (.node 0x2ba (.node 0x531
    (.node 0x9d6 .nil .nil) .nil) (.node 0x7b1 .nil .nil))) (.node 0x161 (.node 0x23c (.node 0x45b
    (.node 0x94b .nil .nil) .nil) (.node 0x68c .nil .nil)) (.node 0x335 (.node 0x5a3
    (.node 0xae8 .nil .nil) .nil) (.node 0x847 .nil .nil)))) (.node 0xa5 (.node 0x11d (.node 0x20a
    (.node 0x417 (.node 0x917 .nil .nil) .nil) (.node 0x63f .nil .nil)) (.node 0x2f5 (.node 0x56d
    (.node 0xa28 .nil .nil) .nil) (.node 0x7f2 .nil .nil))) (.node 0x199 (.node 0x27a (.node 0x500
    (.node 0x990 .nil .nil) .nil) (.node 0x740 .nil .nil)) (.node 0x37a (.node 0x5da
    (.node 0xb4d .nil .nil) .nil) (.node 0x899 .nil .nil))))) (.node 0x4f (.node 0x8b (.node 0x102
    (.node 0x1f3 (.node 0x3f1 (.node 0x8fd .nil .nil) .nil) (.node 0x625 .nil .nil)) (.node 0x2d7
    (.node 0x54b (.node 0x9ff .nil .nil) .nil) (.node 0x7cc .nil .nil))) (.node 0x17e (.node 0x259
    (.node 0x475 (.node 0x96a .nil .nil) .nil) (.node 0x6fc .nil .nil)) (.node 0x35a (.node 0x5bf
    (.node 0xb26 .nil .nil) .nil) (.node 0x870 .nil .nil)))) (.node 0xc3 (.node 0x13a (.node 0x221
    (.node 0x43e (.node 0x934 .nil .nil) .nil) (.node 0x65f .nil .nil)) (.node 0x319 (.node 0x588
    (.node 0xa96 .nil .nil) .nil) (.node 0x82d .nil .nil))) (.node 0x1b5 (.node 0x29f (.node 0x518
    (.node 0x9b1 .nil .nil) .nil) (.node 0x791 .nil .nil)) (.node 0x39d (.node 0x5ed .nil .nil)
    (.node 0x8cb .nil .nil)))))) (.node 0x1d (.node 0x3e (.node 0x76 (.node 0xf6 (.node 0x1e4
    (.node 0x3d2 (.node 0x8ee .nil .nil) .nil) (.node 0x613 .nil .nil)) (.node 0x2cc (.node 0x53b
    (.node 0x9e7 .nil .nil) .nil) (.node 0x7c0 .nil .nil))) (.node 0x16f (.node 0x246 (.node 0x46b
    (.node 0x95b .nil .nil) .nil) (.node 0x6e7 .nil .nil)) (.node 0x34b (.node 0x5b3
    (.node 0xb0c .nil .nil) .nil) (.node 0x85c .nil .nil)))) (.node 0xb5 (.node 0x12c (.node 0x219
    (.node 0x42a (.node 0x928 .nil .nil) .nil) (.node 0x64d .nil .nil)) (.node 0x30a (.node 0x57b
    (.node 0xa6e .nil .nil) .nil) (.node 0x804 .nil .nil))) (.node 0x1aa (.node 0x28f (.node 0x50d
    (.node 0x9a0 .nil .nil) .nil) (.node 0x75d .nil .nil)) (.node 0x38a (.node 0x5e5
    (.node 0xb6a .nil .nil) .nil) (.node 0x8af .nil .nil))))) (.node 0x5d (.node 0x99 (.node 0x10d
    (.node 0x202 (.node 0x402 (.node 0x909 .nil .nil) .nil) (.node 0x632 .nil .nil)) (.node 0x2e8
    (.node 0x559 (.node 0xa0f .nil .nil) .nil) (.node 0x7e6 .nil .nil))) (.node 0x18b (.node 0x26b
    (.node 0x483 (.node 0x97a .nil .nil) .nil) (.node 0x707 .nil .nil)) (.node 0x367 (.node 0x5cd
    (.node 0xb41 .nil .nil) .nil) (.node 0x883 .nil .nil)))) (.node 0xd6 (.node 0x146 (.node 0x22f
    (.node 0x451 (.node 0x93e .nil .nil) .nil) (.node 0x66d .nil .nil)) (.node 0x325 (.node 0x596
    (.node 0xac5 .nil .nil) .nil) (.node 0x83d .nil .nil))) (.node 0x1c3 (.node 0x2a9 (.node 0x525
    (.node 0x9c0 .nil .nil) .nil) (.node 0x7a0 .nil .nil)) (.node 0x3a9 (.node 0x5f8 .nil .nil)
    (.node 0x8d6 .nil .nil))))))) (.node 0xb (.node 0x12 (.node 0x35 (.node 0x71 (.node 0xeb
    (.node 0x1de (.node 0x3b7 (.node 0x8e9 .nil .nil) .nil) (.node 0x60b .nil .nil)) (.node 0x2c3
    (.node 0x535 (.node 0x9e0 .nil .nil) .nil) (.node 0x7b8 .nil .nil))) (.node 0x167 (.node 0x241
    (.node 0x462 (.node 0x954 .nil .nil) .nil) (.node 0x6b3 .nil .nil)) (.node 0x33e (.node 0x5ac
    (.node 0xb04 .nil .nil) .nil) (.node 0x852 .nil .nil)))) (.node 0xaa (.node 0x122 (.node 0x214
    (.node 0x420 (.node 0x920 .nil .nil) .nil) (.node 0x647 .nil .nil)) (.node 0x2fe (.node 0x574
    (.node 0xa2d .nil .nil) .nil) (.node 0x7fa .nil .nil))) (.node 0x1a2 (.node 0x283 (.node 0x508
    (.node 0x99b .nil .nil) .nil) (.node 0x74a .nil .nil)) (.node 0x382 (.node 0x5df
    (.node 0xb5b .nil .nil) .nil) (.node 0x8a4 .nil .nil))))) (.node 0x58 (.node 0x91 (.node 0x106
    (.node 0x1f9 (.node 0x3f9 (.node 0x904 .nil .nil) .nil) (.node 0x62a .nil .nil)) (.node 0x2e1
    (.node 0x550 (.node 0xa05 .nil .nil) .nil) (.node 0x7da .nil .nil))) (.node 0x182 (.node 0x262
    (.node 0x479 (.node 0x974 .nil .nil) .nil) (.node 0x703 .nil .nil)) (.node 0x363 (.node 0x5c8
    (.node 0xb3b .nil .nil) .nil) (.node 0x87a .nil .nil)))) (.node 0xcd (.node 0x141 (.node 0x22a
    (.node 0x448 (.node 0x939 .nil .nil) .nil) (.node 0x664 .nil .nil)) (.node 0x31f (.node 0x58d
    (.node 0xac2 .nil .nil) .nil) (.node 0x833 .nil .nil))) (.node 0x1bd (.node 0x2a4 (.node 0x520
    (.node 0x9bb .nil .nil) .nil) (.node 0x79b .nil .nil)) (.node 0x3a7 (.node 0x5f3 .nil .nil)
    (.node 0x8d0 .nil .nil)))))) (.node 0x26 (.node 0x45 (.node 0x7e (.node 0xfb (.node 0x1ed
    (.node 0x3eb (.node 0x8f2 .nil .nil) .nil) (.node 0x61b .nil .nil)) (.node 0x2d1 (.node 0x546
    (.node 0x9f4 .nil .nil) .nil) (.node 0x7c6 .nil .nil))) (.node 0x175 (.node 0x250 (.node 0x471
    (.node 0x962 .nil .nil) .nil) (.node 0x6f1 .nil .nil)) (.node 0x350 (.node 0x5b9
    (.node 0xb10 .nil .nil) .nil) (.node 0x865 .nil .nil)))) (.node 0xba (.node 0x130 (.node 0x21d
    (.node 0x435 (.node 0x92d .nil .nil) .nil) (.node 0x657 .nil .nil)) (.node 0x313 (.node 0x583
    (.node 0xa76 .nil .nil) .nil) (.node 0x80c .nil .nil))) (.node 0x1ae (.node 0x297 (.node 0x511
    (.node 0x9a8 .nil .nil) .nil) (.node 0x765 .nil .nil)) (.node 0x394 (.node 0x5e9
    (.node 0xb76 .nil .nil) .nil) (.node 0x8c3 .nil .nil))))) (.node 0x61 (.node 0x9d (.node 0x116
    (.node 0x206 (.node 0x40c (.node 0x90f .nil .nil) .nil) (.node 0x638 .nil .nil)) (.node 0x2ef
    (.node 0x55f (.node 0xa1e .nil .nil) .nil) (.node 0x7ed .nil .nil))) (.node 0x192 (.node 0x274
    (.node 0x4b5 (.node 0x984 .nil .nil) .nil) (.node 0x713 .nil .nil)) (.node 0x372 (.node 0x5d2
    (.node 0xb46 .nil .nil) .nil) (.node 0x88e .nil .nil)))) (.node 0xdb (.node 0x154 (.node 0x234
    (.node 0x456 (.node 0x946 .nil .nil) .nil) (.node 0x678 .nil .nil)) (.node 0x32e (.node 0x59e
    (.node 0xae3 .nil .nil) .nil) (.node 0x83f .nil .nil))) (.node 0x1cb (.node 0x2b2 (.node 0x52b
    (.node 0x9ca .nil .nil) .nil) (.node 0x7a9 .nil .nil)) (.node 0x3ad (.node 0x5ff .nil .nil)
    (.node 0x8dd .nil .nil))))))))

noncomputable def offsets1 : NatTable :=
  (.node 0x4 (.node 0x8 (.node 0x11 (.node 0x30 (.node 0x6e (.node 0xe5 (.node 0x1d8 (.node 0x3b2
    (.node 0x8e6 .nil .nil) .nil) (.node 0x609 .nil .nil)) (.node 0x2c0 (.node 0x533
    (.node 0x9db .nil .nil) .nil) (.node 0x7b3 .nil .nil))) (.node 0x163 (.node 0x23e (.node 0x45e
    (.node 0x94f .nil .nil) .nil) (.node 0x691 .nil .nil)) (.node 0x33a (.node 0x5aa
    (.node 0xb01 .nil .nil) .nil) (.node 0x84e .nil .nil)))) (.node 0xa7 (.node 0x120 (.node 0x210
    (.node 0x41b (.node 0x91d .nil .nil) .nil) (.node 0x644 .nil .nil)) (.node 0x2fb (.node 0x56f
    (.node 0xa2b .nil .nil) .nil) (.node 0x7f8 .nil .nil))) (.node 0x19d (.node 0x280 (.node 0x504
    (.node 0x996 .nil .nil) .nil) (.node 0x748 .nil .nil)) (.node 0x37d (.node 0x5dc
    (.node 0xb58 .nil .nil) .nil) (.node 0x89e .nil .nil))))) (.node 0x53 (.node 0x8d (.node 0x104
    (.node 0x1f5 (.node 0x3f6 (.node 0x900 .nil .nil) .nil) (.node 0x627 .nil .nil)) (.node 0x2da
    (.node 0x54d (.node 0xa01 .nil .nil) .nil) (.node 0x7d2 .nil .nil))) (.node 0x180 (.node 0x25c
    (.node 0x477 (.node 0x96c .nil .nil) .nil) (.node 0x701 .nil .nil)) (.node 0x35d (.node 0x5c6
    (.node 0xb38 .nil .nil) .nil) (.node 0x872 .nil .nil)))) (.node 0xcb (.node 0x13f (.node 0x224
    (.node 0x444 (.node 0x937 .nil .nil) .nil) (.node 0x661 .nil .nil)) (.node 0x31c (.node 0x58a
    (.node 0xaa3 .nil .nil) .nil) (.node 0x82f .nil .nil))) (.node 0x1bb (.node 0x2a1 (.node 0x51b
    (.node 0x9b6 .nil .nil) .nil) (.node 0x796 .nil .nil)) (.node 0x3a0 (.node 0x5ef .nil .nil)
    (.node 0x8cd .nil .nil)))))) (.node 0x21 (.node 0x40 (.node 0x79 (.node 0xf8 (.node 0x1ea
    (.node 0x3e8 (.node 0x8f0 .nil .nil) .nil) (.node 0x617 .nil .nil)) (.node 0x2cf (.node 0x53f
    (.node 0x9f0 .nil .nil) .nil) (.node 0x7c2 .nil .nil))) (.node 0x172 (.node 0x24a (.node 0x46e
    (.node 0x95d .nil .nil) .nil) (.node 0x6ee .nil .nil)) (.node 0x34d (.node 0x5b6
    (.node 0xb0e .nil .nil) .nil) (.node 0x861 .nil .nil)))) (.node 0xb8 (.node 0x12e (.node 0x21b
    (.node 0x42f (.node 0x92b .nil .nil) .nil) (.node 0x653 .nil .nil)) (.node 0x30e (.node 0x581
    (.node 0xa72 .nil .nil) .nil) (.node 0x808 .nil .nil))) (.node 0x1ac (.node 0x293 (.node 0x50f
    (.node 0x9a3 .nil .nil) .nil) (.node 0x761 .nil .nil)) (.node 0x38e (.node 0x5e7
    (.node 0xb70 .nil .nil) .nil) (.node 0x8c0 .nil .nil))))) (.node 0x5f (.node 0x9b (.node 0x113
    (.node 0x204 (.node 0x408 (.node 0x90b .nil .nil) .nil) (.node 0x634 .nil .nil)) (.node 0x2eb
    (.node 0x55c (.node 0xa15 .nil .nil) .nil) (.node 0x7e8 .nil .nil))) (.node 0x190 (.node 0x26e
    (.node 0x4a3 (.node 0x980 .nil .nil) .nil) (.node 0x70f .nil .nil)) (.node 0x36d (.node 0x5cf
    (.node 0xb43 .nil .nil) .nil) (.node 0x88a .nil .nil)))) (.node 0xd9 (.node 0x14e (.node 0x231
    (.node 0x454 (.node 0x941 .nil .nil) .nil) (.node 0x674 .nil .nil)) (.node 0x32a (.node 0x59a
    (.node 0xadf .nil .nil) .nil) (.node 0x83e .nil .nil))) (.node 0x1c9 (.node 0x2ac (.node 0x527
    (.node 0x9c7 .nil .nil) .nil) (.node 0x7a4 .nil .nil)) (.node 0x3ab (.node 0x5fd .nil .nil)
    (.node 0x8d9 .nil .nil))))))) (.node 0xd (.node 0x19 (.node 0x3b (.node 0x74 (.node 0xef
    (.node 0x1e2 (.node 0x3cd (.node 0x8ec .nil .nil) .nil) (.node 0x611 .nil .nil)) (.node 0x2c7
    (.node 0x537 (.node 0x9e2 .nil .nil) .nil) (.node 0x7bd .nil .nil))) (.node 0x16c (.node 0x243
    (.node 0x469 (.node 0x956 .nil .nil) .nil) (.node 0x6b7 .nil .nil)) (.node 0x348 (.node 0x5af
    (.node 0xb06 .nil .nil) .nil) (.node 0x854 .nil .nil)))) (.node 0xaf (.node 0x126 (.node 0x216
    (.node 0x426 (.node 0x925 .nil .nil) .nil) (.node 0x64a .nil .nil)) (.node 0x303 (.node 0x577
    (.node 0xa46 .nil .nil) .nil) (.node 0x7fe .nil .nil))) (.node 0x1a6 (.node 0x289 (.node 0x50b
    (.node 0x99d .nil .nil) .nil) (.node 0x757 .nil .nil)) (.node 0x386 (.node 0x5e3
    (.node 0xb61 .nil .nil) .nil) (.node 0x8aa .nil .nil))))) (.node 0x5b (.node 0x96 (.node 0x10a
    (.node 0x1fc (.node 0x3fd (.node 0x906 .nil .nil) .nil) (.node 0x62e .nil .nil)) (.node 0x2e4
    (.node 0x554 (.node 0xa07 .nil .nil) .nil) (.node 0x7e0 .nil .nil))) (.node 0x188 (.node 0x265
    (.node 0x47f (.node 0x976 .nil .nil) .nil) (.node 0x705 .nil .nil)) (.node 0x365 (.node 0x5ca
    (.node 0xb3d .nil .nil) .nil) (.node 0x87f .nil .nil)))) (.node 0xd1 (.node 0x144 (.node 0x22c
    (.node 0x44d (.node 0x93c .nil .nil) .nil) (.node 0x66a .nil .nil)) (.node 0x321 (.node 0x593
    (.node 0xac3 .nil .nil) .nil) (.node 0x835 .nil .nil))) (.node 0x1c0 (.node 0x2a7 (.node 0x522
    (.node 0x9be .nil .nil) .nil) (.node 0x79e .nil .nil)) (.node 0x3a8 (.node 0x5f5 .nil .nil)
    (.node 0x8d4 .nil .nil)))))) (.node 0x2b (.node 0x4d (.node 0x83 (.node 0xfe (.node 0x1ef
    (.node 0x3ed (.node 0x8f9 .nil .nil) .nil) (.node 0x622 .nil .nil)) (.node 0x2d4 (.node 0x548
    (.node 0x9fa .nil .nil) .nil) (.node 0x7c8 .nil .nil))) (.node 0x17b (.node 0x253 (.node 0x473
    (.node 0x967 .nil .nil) .nil) (.node 0x6f7 .nil .nil)) (.node 0x355 (.node 0x5bd
    (.node 0xb18 .nil .nil) .nil) (.node 0x86c .nil .nil)))) (.node 0xbf (.node 0x134 (.node 0x21f
    (.node 0x439 (.node 0x930 .nil .nil) .nil) (.node 0x65b .nil .nil)) (.node 0x316 (.node 0x585
    (.node 0xa90 .nil .nil) .nil) (.node 0x810 .nil .nil))) (.node 0x1b2 (.node 0x29c (.node 0x514
    (.node 0x9ac .nil .nil) .nil) (.node 0x77b .nil .nil)) (.node 0x398 (.node 0x5eb .nil .nil)
    (.node 0x8c8 .nil .nil))))) (.node 0x64 (.node 0xa0 (.node 0x119 (.node 0x208 (.node 0x411
    (.node 0x914 .nil .nil) .nil) (.node 0x63a .nil .nil)) (.node 0x2f2 (.node 0x563
    (.node 0xa23 .nil .nil) .nil) (.node 0x7ef .nil .nil))) (.node 0x195 (.node 0x277 (.node 0x4b9
    (.node 0x98a .nil .nil) .nil) (.node 0x71c .nil .nil)) (.node 0x378 (.node 0x5d8
    (.node 0xb48 .nil .nil) .nil) (.node 0x891 .nil .nil)))) (.node 0xe0 (.node 0x159 (.node 0x23a
    (.node 0x459 (.node 0x949 .nil .nil) .nil) (.node 0x67c .nil .nil)) (.node 0x331 (.node 0x5a1
    (.node 0xae6 .nil .nil) .nil) (.node 0x844 .nil .nil))) (.node 0x1cd (.node 0x2b5 (.node 0x52e
    (.node 0x9cf .nil .nil) .nil) (.node 0x7af .nil .nil)) (.node 0x3af (.node 0x603 .nil .nil)
    (.node 0x8df .nil .nil))))))))

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1, bytes2].flatten
  instrs := instrs0 ++ instrs1
  relocs := [⟨0x31, .plt32, "__shgetc", (-4)⟩, ⟨0xa1, .plt32, "__shgetc", (-4)⟩,
    ⟨0xab, .plt32, "__shgetc", (-4)⟩, ⟨0x19e, .plt32, "__shgetc", (-4)⟩,
    ⟨0x306, .pc32, "p10s.1", (-4)⟩, ⟨0x336, .plt32, "scanexp", (-4)⟩,
    ⟨0x36e, .plt32, "__errno_location", (-4)⟩, ⟨0x37e, .plt32, "__shlim", (-4)⟩,
    ⟨0x3b3, .plt32, "__errno_location", (-4)⟩, ⟨0x3ce, .plt32, "__errno_location", (-4)⟩,
    ⟨0x693, .pc32, ".rodata", 1920⟩, ⟨0x6b9, .pc32, ".rodata", 1920⟩,
    ⟨0x70b, .pc32, ".rodata", 1972⟩, ⟨0x744, .pc32, ".rodata", 1972⟩,
    ⟨0x7d6, .pc32, ".rodata", 2028⟩, ⟨0xa0b, .pc32, ".rodata", 2036⟩,
    ⟨0xac7, .pc32, ".rodata", 1904⟩]
  links := []
  offsets := (.node 0x0 offsets0 offsets1)
  firsts := (.node 0x0 (.node 0xf (.node 0x12 (.node 0x1f (.node 0x33 (.node 0x68 (.node 0xd0
    (.node 0x1a3 .nil .nil) (.node 0x258 .nil .nil)) (.node 0x131 (.node 0x203 .nil .nil) .nil))
    (.node 0x9e (.node 0x103 (.node 0x1cc .nil .nil) (.node 0x26f .nil .nil)) (.node 0x174
    (.node 0x231 .nil .nil) .nil))) (.node 0x51 (.node 0x80 (.node 0xed (.node 0x1b7 .nil .nil)
    (.node 0x265 .nil .nil)) (.node 0x151 (.node 0x21b .nil .nil) .nil)) (.node 0xb0 (.node 0x11a
    (.node 0x1db .nil .nil) .nil) (.node 0x18a (.node 0x249 .nil .nil) .nil)))) (.node 0x2d
    (.node 0x3f (.node 0x74 (.node 0xe6 (.node 0x1ae .nil .nil) (.node 0x25f .nil .nil))
    (.node 0x146 (.node 0x210 .nil .nil) .nil)) (.node 0xa7 (.node 0x10e
    (.node 0x1d3 .nil .nil) .nil) (.node 0x17d (.node 0x23e .nil .nil) .nil))) (.node 0x5d
    (.node 0x88 (.node 0xf8 (.node 0x1c4 .nil .nil) (.node 0x26a .nil .nil)) (.node 0x161
    (.node 0x228 .nil .nil) .nil)) (.node 0xbb (.node 0x12a (.node 0x1f0 .nil .nil) .nil)
    (.node 0x198 (.node 0x252 .nil .nil) .nil))))) (.node 0x17 (.node 0x28 (.node 0x39 (.node 0x6d
    (.node 0xe0 (.node 0x1a6 .nil .nil) (.node 0x25c .nil .nil)) (.node 0x140
    (.node 0x20a .nil .nil) .nil)) (.node 0xa2 (.node 0x108 (.node 0x1d1 .nil .nil)
    (.node 0x272 .nil .nil)) (.node 0x178 (.node 0x239 .nil .nil) .nil))) (.node 0x59 (.node 0x84
    (.node 0xf1 (.node 0x1be .nil .nil) (.node 0x267 .nil .nil)) (.node 0x158
    (.node 0x222 .nil .nil) .nil)) (.node 0xb4 (.node 0x11f (.node 0x1e4 .nil .nil) .nil)
    (.node 0x18e (.node 0x24d .nil .nil) .nil)))) (.node 0x30 (.node 0x44 (.node 0x7c (.node 0xea
    (.node 0x1b2 .nil .nil) (.node 0x263 .nil .nil)) (.node 0x14b (.node 0x215 .nil .nil) .nil))
    (.node 0xab (.node 0x114 (.node 0x1d7 .nil .nil) .nil) (.node 0x183
    (.node 0x244 .nil .nil) .nil))) (.node 0x63 (.node 0x90 (.node 0x101 (.node 0x1c6 .nil .nil)
    (.node 0x26c .nil .nil)) (.node 0x16c (.node 0x22c .nil .nil) .nil)) (.node 0xc0 (.node 0x12d
    (.node 0x1f6 .nil .nil) .nil) (.node 0x19f (.node 0x256 .nil .nil) .nil)))))) (.node 0x11
    (.node 0x14 (.node 0x25 (.node 0x35 (.node 0x6a (.node 0xdc (.node 0x1a4 .nil .nil)
    (.node 0x259 .nil .nil)) (.node 0x133 (.node 0x205 .nil .nil) .nil)) (.node 0xa0 (.node 0x104
    (.node 0x1d0 .nil .nil) (.node 0x270 .nil .nil)) (.node 0x176 (.node 0x235 .nil .nil) .nil)))
    (.node 0x55 (.node 0x81 (.node 0xee (.node 0x1bb .nil .nil) (.node 0x266 .nil .nil))
    (.node 0x156 (.node 0x21f .nil .nil) .nil)) (.node 0xb2 (.node 0x11d
    (.node 0x1de .nil .nil) .nil) (.node 0x18c (.node 0x24a .nil .nil) .nil)))) (.node 0x2f
    (.node 0x41 (.node 0x78 (.node 0xe9 (.node 0x1af .nil .nil) (.node 0x260 .nil .nil))
    (.node 0x148 (.node 0x213 .nil .nil) .nil)) (.node 0xa9 (.node 0x111
    (.node 0x1d4 .nil .nil) .nil) (.node 0x17e (.node 0x243 .nil .nil) .nil))) (.node 0x60
    (.node 0x8b (.node 0x100 (.node 0x1c5 .nil .nil) (.node 0x26b .nil .nil)) (.node 0x16a
    (.node 0x22a .nil .nil) .nil)) (.node 0xbd (.node 0x12c (.node 0x1f4 .nil .nil) .nil)
    (.node 0x19a (.node 0x253 .nil .nil) .nil))))) (.node 0x1b (.node 0x2b (.node 0x3d (.node 0x71
    (.node 0xe4 (.node 0x1ab .nil .nil) (.node 0x25d .nil .nil)) (.node 0x142
    (.node 0x20c .nil .nil) .nil)) (.node 0xa5 (.node 0x10b (.node 0x1d2 .nil .nil)
    (.node 0x274 .nil .nil)) (.node 0x17a (.node 0x23b .nil .nil) .nil))) (.node 0x5b (.node 0x86
    (.node 0xf2 (.node 0x1c0 .nil .nil) (.node 0x268 .nil .nil)) (.node 0x15a
    (.node 0x224 .nil .nil) .nil)) (.node 0xb5 (.node 0x126 (.node 0x1ea .nil .nil) .nil)
    (.node 0x190 (.node 0x251 .nil .nil) .nil)))) (.node 0x32 (.node 0x49 (.node 0x7e (.node 0xec
    (.node 0x1b6 .nil .nil) (.node 0x264 .nil .nil)) (.node 0x14e (.node 0x219 .nil .nil) .nil))
    (.node 0xad (.node 0x117 (.node 0x1d8 .nil .nil) .nil) (.node 0x188
    (.node 0x248 .nil .nil) .nil))) (.node 0x66 (.node 0x99 (.node 0x102 (.node 0x1cb .nil .nil)
    (.node 0x26e .nil .nil)) (.node 0x170 (.node 0x22e .nil .nil) .nil)) (.node 0xc5 (.node 0x12f
    (.node 0x1f8 .nil .nil) .nil) (.node 0x1a1 (.node 0x257 .nil .nil) .nil)))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0] (.node [2, 3] (.node [2, 1]
    (.node [1, 2, 2, 2, 2, 0] (.node [2, 1] (.node [2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0] (.node [1] .nil .nil) (.node [1] .nil .nil))
    (.node [2, 1] (.node [2, 1] .nil .nil) .nil)) (.node [2, 1] (.node [1]
    (.node [2, 2, 4, 1] .nil .nil) (.node [1] .nil .nil)) (.node [2, 0]
    (.node [2, 2, 2, 0] .nil .nil) .nil))) (.node [2, 2, 2, 0] (.node [1] (.node [1]
    (.node [2, 2, 2, 1] .nil .nil) (.node [1] .nil .nil)) (.node [2, 1, 2, 2, 1]
    (.node [2, 2, 2, 1] .nil .nil) .nil)) (.node [2, 1] (.node [2, 2, 1]
    (.node [3, 3, 0] .nil .nil) .nil) (.node [4, 1] (.node [1] .nil .nil) .nil)))) (.node [2, 3]
    (.node [2, 1] (.node [2, 2, 2, 1] (.node [2, 2, 1] (.node [1] .nil .nil)
    (.node [1] .nil .nil)) (.node [2, 1] (.node [2, 1, 2] .nil .nil) .nil)) (.node [2, 1]
    (.node [2, 1, 0] (.node [1] .nil .nil) .nil) (.node [2]
    (.node [1, 1, 1, 2, 0] .nil .nil) .nil))) (.node [2, 2, 1] (.node [2, 4, 1]
    (.node [2, 3, 3, 3, 3, 3, 3, 3] (.node [1] .nil .nil) (.node [1] .nil .nil))
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 0] (.node [3, 1] .nil .nil) .nil)) (.node [4, 1] (.node [1, 1]
    (.node [2, 2, 2, 0] .nil .nil) .nil) (.node [2, 1] (.node [1] .nil .nil) .nil)))))
    (.node [2, 1, 2, 0] (.node [2, 1, 2] (.node [2, 1, 2, 0] (.node [2, 1, 1, 3]
    (.node [2, 2, 2, 1] (.node [2, 2, 2, 1, 1] .nil .nil) (.node [2] .nil .nil)) (.node [2, 1]
    (.node [2, 1] .nil .nil) .nil)) (.node [2, 2, 1] (.node [2, 1, 0] (.node [1] .nil .nil)
    (.node [2, 1] .nil .nil)) (.node [4, 1] (.node [2, 1] .nil .nil) .nil))) (.node [2, 1]
    (.node [2, 1] (.node [1] (.node [2, 1] .nil .nil) (.node [1] .nil .nil)) (.node [2, 2]
    (.node [2, 1] .nil .nil) .nil)) (.node [2] (.node [2, 2, 2, 2, 2, 4, 1]
    (.node [2, 2, 2, 2, 1, 0] .nil .nil) .nil) (.node [2, 0]
    (.node [2, 2, 2, 1] .nil .nil) .nil)))) (.node [2, 3] (.node [2, 2, 2, 2, 1] (.node [2, 1]
    (.node [2, 1] (.node [1, 1, 1, 1] .nil .nil) (.node [0] .nil .nil)) (.node [2, 2, 2]
    (.node [2, 2, 3, 1] .nil .nil) .nil)) (.node [2, 1] (.node [2, 1, 0]
    (.node [1] .nil .nil) .nil) (.node [2, 2, 2, 2, 1] (.node [2, 1, 2, 1] .nil .nil) .nil)))
    (.node [2, 3, 1] (.node [2, 2, 2, 2, 2, 2, 2, 3, 1] (.node [1]
    (.node [2, 3, 2, 1, 1] .nil .nil) (.node [3, 1] .nil .nil)) (.node [2, 2, 2, 1]
    (.node [4, 1] .nil .nil) .nil)) (.node [2, 2, 2, 2, 1] (.node [1, 1]
    (.node [2, 1] .nil .nil) .nil) (.node [1, 1] (.node [1] .nil .nil) .nil)))))) (.node [2]
    (.node [2, 2, 1] (.node [2, 2, 1] (.node [2, 2, 2, 1] (.node [2, 2, 0] (.node [2, 2, 1, 3]
    (.node [4, 1] .nil .nil) (.node [2, 1, 1] .nil .nil))
    (.node [2, 2, 3, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1] (.node [2, 2, 2, 2, 0] .nil .nil) .nil))
    (.node [4, 1] (.node [2, 2, 1, 0] (.node [0] .nil .nil) (.node [2, 1] .nil .nil))
    (.node [2, 1] (.node [2, 2, 1, 0] .nil .nil) .nil))) (.node [1, 2, 2, 0] (.node [2, 2, 1]
    (.node [2, 2, 3] (.node [2, 3, 1] .nil .nil) (.node [1] .nil .nil)) (.node [2, 1]
    (.node [2, 3, 1] .nil .nil) .nil)) (.node [2, 1] (.node [4, 1]
    (.node [2, 2, 2, 2, 1, 0] .nil .nil) .nil) (.node [2, 1] (.node [2, 1, 1] .nil .nil) .nil))))
    (.node [0] (.node [2, 4, 1] (.node [2, 2, 2, 1] (.node [0] (.node [1, 1, 1] .nil .nil)
    (.node [2, 2, 1] .nil .nil)) (.node [2, 2, 1] (.node [2, 1] .nil .nil) .nil)) (.node [2, 1]
    (.node [2, 1, 0] (.node [1, 1, 1] .nil .nil) .nil) (.node [2, 2, 2, 2, 0]
    (.node [1] .nil .nil) .nil))) (.node [2, 1, 2] (.node [2, 2, 2, 2, 1] (.node [3]
    (.node [1] .nil .nil) (.node [1] .nil .nil)) (.node [2, 1] (.node [2, 1] .nil .nil) .nil))
    (.node [2, 2, 1] (.node [1] (.node [2, 2] .nil .nil) .nil) (.node [2, 1, 2, 1, 1]
    (.node [2, 1, 1] .nil .nil) .nil))))) (.node [2, 2, 2, 1] (.node [2, 0] (.node [2, 0]
    (.node [2, 2, 0] (.node [2, 0] (.node [1, 1, 1] .nil .nil) (.node [4, 1] .nil .nil))
    (.node [2, 2, 2, 0] (.node [2, 2, 2, 1] .nil .nil) .nil)) (.node [2, 1] (.node [2, 1, 0]
    (.node [1] .nil .nil) (.node [1, 0] .nil .nil)) (.node [2, 3, 1]
    (.node [1, 2, 0] .nil .nil) .nil))) (.node [1, 2] (.node [4, 1] (.node [2, 2, 3, 3, 1, 11]
    (.node [2, 2, 2, 1] .nil .nil) (.node [2, 1] .nil .nil)) (.node [2, 2, 2, 2, 2, 3, 1]
    (.node [2, 2, 2, 1] .nil .nil) .nil)) (.node [2, 2, 4, 2, 4, 1] (.node [2, 2, 2, 1]
    (.node [2, 2, 2, 2, 1, 0] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 2, 1, 0]
    (.node [1] .nil .nil) .nil)))) (.node [2] (.node [2, 2, 2, 2, 2, 1, 2, 1] (.node [2, 1]
    (.node [3] (.node [1] .nil .nil) (.node [1] .nil .nil)) (.node [2, 2, 0]
    (.node [2, 1] .nil .nil) .nil)) (.node [2, 2, 1] (.node [2, 1, 0]
    (.node [1, 1, 1] .nil .nil) .nil) (.node [2, 1] (.node [1] .nil .nil) .nil))) (.node [2, 1]
    (.node [2, 2, 2, 4, 1] (.node [3] (.node [1] .nil .nil) (.node [0] .nil .nil))
    (.node [2, 2, 2, 0] (.node [2, 2, 2] .nil .nil) .nil))
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1] (.node [2, 2]
    (.node [2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1] .nil .nil) .nil) (.node [1, 1]
    (.node [1] .nil .nil) .nil)))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc03e5f
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ffff (.node 0x34d0 (.node 0x12 .nil .nil)
    (.node 0x0 .nil .nil)) (.node 0xbfd0 (.node 0xfe73 .nil .nil) .nil)) (.node 0x8138 (.node 0x0
    (.node 0x12 .nil .nil) (.node 0x0 .nil .nil)) (.node 0x3e33 (.node 0xfc32 .nil .nil) .nil)))
    (.node 0x6dff81ffc0df5e (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff3f
    (.node 0x8000803010 .nil .nil) (.node 0x0 .nil .nil)) (.node 0x3ef3
    (.node 0xb430 .nil .nil) .nil)) (.node 0x815b (.node 0x8418
    (.node 0x6dff81ffc00fd2 .nil .nil) .nil) (.node 0x3c30 (.node 0x0 .nil .nil) .nil))))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fbff (.node 0x0 .nil .nil) (.node 0x0 .nil .nil)) (.node 0xb550
    (.node 0xb631 .nil .nil) .nil)) (.node 0x813b (.node 0x811b (.node 0x0 .nil .nil) .nil)
    (.node 0x3c30 (.node 0x10 .nil .nil) .nil))) (.node 0x6dff81ffc0ff7e (.node 0x6dff81ffc0ff3d
    (.node 0x6dff81ffc00fd7 (.node 0x0 .nil .nil) (.node 0x0 .nil .nil)) (.node 0x3ef2
    (.node 0xb431 .nil .nil) .nil)) (.node 0x8418 (.node 0x11 (.node 0xb430 .nil .nil) .nil)
    (.node 0xb010 (.node 0x0 .nil .nil) .nil))))) (.node 0x6dff81ffc0df7b (.node 0x6dff81ffc0ff73
    (.node 0x6dff81ffc0df7d (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0fefd (.node 0x12 .nil .nil)
    (.node 0x28 .nil .nil)) (.node 0xbfd2 (.node 0xb630 .nil .nil) .nil)) (.node 0x88138
    (.node 0x811b (.node 0x0 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x3e30
    (.node 0x4010 .nil .nil) .nil))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0fffd (.node 0x0
    (.node 0x3001 .nil .nil) (.node 0x0 .nil .nil)) (.node 0x3eb1 (.node 0xb431 .nil .nil) .nil))
    (.node 0x8118 (.node 0x8419 (.node 0xa010 .nil .nil) .nil) (.node 0x3430
    (.node 0x3000 .nil .nil) .nil)))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0dfff
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0xdff0000800010 .nil .nil)
    (.node 0x0 .nil .nil)) (.node 0xb410 (.node 0xb430 .nil .nil) .nil)) (.node 0x813b
    (.node 0x811b (.node 0x0 .nil .nil) .nil) (.node 0x3c35 (.node 0x8000803011 .nil .nil) .nil)))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0fffc (.node 0x0 (.node 0x8000800010 .nil .nil)
    (.node 0x8038 .nil .nil)) (.node 0x3ef5 (.node 0xb430 .nil .nil) .nil)) (.node 0x8490
    (.node 0x11 (.node 0xfe33 .nil .nil) .nil) (.node 0x8010 (.node 0x80000 .nil .nil) .nil))))))
    (.node 0x6dff81ffc0df7f (.node 0x6dff81ffc0ff7e (.node 0x6dff81ffc0ff7e
    (.node 0x6dff81ffc0ff7e (.node 0x6dff81ffc0ff36 (.node 0x6dff81ffc0ff3f (.node 0x12 .nil .nil)
    (.node 0x10 .nil .nil)) (.node 0xbfd0 (.node 0xee33 .nil .nil) .nil)) (.node 0x8138
    (.node 0x811b (.node 0x10 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x3e35
    (.node 0xb430 .nil .nil) .nil))) (.node 0x6dff81ffc0dfdf (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ff3f (.node 0x8000803011 .nil .nil) (.node 0x0 .nil .nil)) (.node 0x3eb5
    (.node 0xb431 .nil .nil) .nil)) (.node 0x811b (.node 0x8419 (.node 0x9010 .nil .nil) .nil)
    (.node 0x3c30 (.node 0x8000800010 .nil .nil) .nil)))) (.node 0x6dff81ffc0ff77
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0ff3f (.node 0x8 .nil .nil)
    (.node 0x30 .nil .nil)) (.node 0x9550 (.node 0xb430 .nil .nil) .nil)) (.node 0x813b
    (.node 0x811b (.node 0x10 .nil .nil) .nil) (.node 0x3e30 (.node 0x0 .nil .nil) .nil)))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ffbd (.node 0x6dff81ffc0ffff (.node 0x0 .nil .nil)
    (.node 0x0 .nil .nil)) (.node 0x3ef5 (.node 0xb430 .nil .nil) .nil)) (.node 0x8410 (.node 0x0
    (.node 0xfe33 .nil .nil) .nil) (.node 0x9010 (.node 0x10 .nil .nil) .nil)))))
    (.node 0x6dff81ffc0ff37 (.node 0x6dff81ffc0ff77 (.node 0x6dff81ffc03e1f
    (.node 0x6dff81ffc0fe3f (.node 0x6dff81ffc0ffff (.node 0x12 .nil .nil)
    (.node 0x8008 .nil .nil)) (.node 0xbfd0 (.node 0xb630 .nil .nil) .nil)) (.node 0x813b
    (.node 0x811b (.node 0x0 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x3c30
    (.node 0x4010 .nil .nil) .nil))) (.node 0x6dff81ffc0fe7e (.node 0x6dff81ffc0fffd
    (.node 0x6dff81ffc00fd7 (.node 0x3000 .nil .nil) (.node 0x4002 .nil .nil)) (.node 0x3eb1
    (.node 0xb430 .nil .nil) .nil)) (.node 0x8118 (.node 0x8413 (.node 0x2011 .nil .nil) .nil)
    (.node 0x1c35 (.node 0x0 .nil .nil) .nil)))) (.node 0x6dff81ffc0df7f (.node 0x6dff81ffc0dffd
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff (.node 0x0 .nil .nil) (.node 0x0 .nil .nil))
    (.node 0x3410 (.node 0xb431 .nil .nil) .nil)) (.node 0x813b (.node 0x811b
    (.node 0x30 .nil .nil) .nil) (.node 0x3c31 (.node 0x0 .nil .nil) .nil)))
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff (.node 0x0 .nil .nil)
    (.node 0x30 .nil .nil)) (.node 0x1cb7 (.node 0xb430 .nil .nil) .nil)) (.node 0x4d0
    (.node 0xbfd0 (.node 0xfe33 .nil .nil) .nil) (.node 0x11 (.node 0x0 .nil .nil) .nil)))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b210 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 628) (ForAllInputs (DataRmwPre (π.pc code 628) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 628) + BitVec.ofNat 64 6)) 8)) (subMImm8Effect (π.pc code 628) 6 64 (.sib 12 none 0 (.d8 0x8)) 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b209 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 626) (cmpMImm8Effect (π.pc code 626) 9 64 (.sib 12 none 0 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 12] []) (.flag .SF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 626) (ForAllInputs (DataLoadPre (π.pc code 626) (fun s => AddrMode.addr (.sib 12 none 0 (.d32 0xc0)) s ((π.pc code 626) + BitVec.ofNat 64 9)) 8)) (cmpMImm8Effect (π.pc code 626) 9 64 (.sib 12 none 0 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 210, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b208 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 624) (testR32R32Effect (π.pc code 624) 3 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 56) (.exec (π.pc code 624) (fun s => s.RIP = (π.pc code 624)) (testR32R32Effect (π.pc code 624) 3 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 209, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b207 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 623)

@[cfg_block] noncomputable def b206 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 150, RegMap.args (entryMap (live 206)) 55⟩)

@[cfg_block] noncomputable def b205 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 620) (cmpR32R32Effect (π.pc code 620) 3 15 3) (EffectPart.reads (.flag .SF) [.gpr 15, .gpr 3] []) (.flag .SF)) #v[15, 3]
    (.letOp (n := 56) (.out (π.pc code 620) (cmpR32R32Effect (π.pc code 620) 3 15 3) (EffectPart.reads (.flag .OF) [.gpr 15, .gpr 3] []) (.flag .OF)) #v[15, 3]
    (.letOp (n := 57) (.exec (π.pc code 620) (fun s => s.RIP = (π.pc code 620)) (cmpR32R32Effect (π.pc code 620) 3 15 3) (Reg.operands [.gpr 15, .gpr 3] [])) #v[15, 3]
    (.letOp (n := 58) (.pure (condOp 13)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 199, RegMap.args [(3, 3), (4, 4), (5, 5), (15, 15), (20, 55), (21, 56)] 59⟩ ⟨.local 206, RegMap.args [(3, 3), (4, 4), (5, 5), (15, 15), (20, 55), (21, 56)] 59⟩)))))

@[cfg_block] noncomputable def b204 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 619)

@[cfg_block] noncomputable def b203 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 618)

@[cfg_block] noncomputable def b202 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 616) (cmpR32R32Effect (π.pc code 616) 3 1 14) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 14] []) (.flag .ZF)) #v[1, 14]
    (.letOp (n := 56) (.exec (π.pc code 616) (fun s => s.RIP = (π.pc code 616)) (cmpR32R32Effect (π.pc code 616) 3 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 14]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 207, RegMap.args [(1, 1), (14, 14), (19, 55)] 58⟩ ⟨.local 203, RegMap.args [(1, 1), (14, 14), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b201 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 615)

@[cfg_block] noncomputable def b200 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 614)

@[cfg_block] noncomputable def b199 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 613)

@[cfg_block] noncomputable def b198 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 612)

@[cfg_block] noncomputable def b197 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 199, RegMap.args (entryMap (live 197)) 55⟩)

@[cfg_block] noncomputable def b196 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 608) (movR32M32LowEffect (π.pc code 608) 1 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 608) (ForAllInputs (DataLoadPre (π.pc code 608) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 608) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 608) 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 609) (testR32R32Effect (π.pc code 609) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 609) (fun s => s.RIP = (π.pc code 609)) (testR32R32Effect (π.pc code 609) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 150, RegMap.args [(1, 55), (4, 4), (5, 5), (19, 57)] 60⟩ ⟨.local 197, RegMap.args [(1, 55), (4, 4), (5, 5), (19, 57)] 60⟩))))))

@[cfg_block] noncomputable def b195 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 607)

@[cfg_block] noncomputable def b194 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 605) (cmpR32R32Effect (π.pc code 605) 3 3 15) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 15] []) (.flag .ZF)) #v[3, 15]
    (.letOp (n := 56) (.out (π.pc code 605) (cmpR32R32Effect (π.pc code 605) 3 3 15) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 15] []) (.flag .SF)) #v[3, 15]
    (.letOp (n := 57) (.out (π.pc code 605) (cmpR32R32Effect (π.pc code 605) 3 3 15) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 15] []) (.flag .OF)) #v[3, 15]
    (.letOp (n := 58) (.exec (π.pc code 605) (fun s => s.RIP = (π.pc code 605)) (cmpR32R32Effect (π.pc code 605) 3 3 15) (Reg.operands [.gpr 3, .gpr 15] [])) #v[3, 15]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 198, RegMap.args [(3, 3), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 195, RegMap.args [(3, 3), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b193 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 604) (leaR32Effect (π.pc code 604) 4 15 (.base 5 (.d8 0x3f))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 5] []) (.reg (.gpr 15))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 604) (fun s => s.RIP = (π.pc code 604)) (leaR32Effect (π.pc code 604) 4 15 (.base 5 (.d8 0x3f))) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 194, RegMap.args [(3, 3), (5, 5), (15, 55)] 57⟩)))

@[cfg_block] noncomputable def b192 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 601) (popR64Effect (π.pc code 601) 1 7) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 601) (ForAllInputs (DataPopPre (π.pc code 601))) (popR64Effect (π.pc code 601) 1 7) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 602) (ForAllInputs (DataPopPre (π.pc code 602))) (popR64Effect (π.pc code 602) 2 8) (Reg.operands [.gpr 4] [])) #v[55]
    (cutBlock (π.pc code 603))))

@[cfg_block] noncomputable def b191 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 600)

@[cfg_block] noncomputable def b190 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 599)

@[cfg_block] noncomputable def b189 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 147, RegMap.args (entryMap (live 189)) 56⟩ ⟨.local 190, RegMap.args (entryMap (live 189)) 56⟩))

@[cfg_block] noncomputable def b188 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 595) (addR64Imm8Effect (π.pc code 595) 4 0x20) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 595) (fun s => s.RIP = (π.pc code 595)) (addR64Imm8Effect (π.pc code 595) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 596) (ForAllInputs (DataLoadPre (π.pc code 596) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 596) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 596) 1 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.gpr 4] [])) #v[55]
    (cutBlock (π.pc code 597))))

@[cfg_block] noncomputable def b187 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 594)

@[cfg_block] noncomputable def b186 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 593)

@[cfg_block] noncomputable def b185 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 589) (leaR32Effect (π.pc code 589) 5 0 (.sib 12 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 589) (fun s => s.RIP = (π.pc code 589)) (leaR32Effect (π.pc code 589) 5 0 (.sib 12 none 0 (.d8 0x4))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 590) (andEaxImm32Effect (π.pc code 590) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 590) (fun s => s.RIP = (π.pc code 590)) (andEaxImm32Effect (π.pc code 590) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 591) (cmpR32R32Effect (π.pc code 591) 3 0 13) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 591) (fun s => s.RIP = (π.pc code 591)) (cmpR32R32Effect (π.pc code 591) 3 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 183, RegMap.args [(0, 57), (12, 12), (13, 13), (19, 59)] 62⟩ ⟨.local 186, RegMap.args [(0, 57), (12, 12), (13, 13), (19, 59)] 62⟩))))))))

@[cfg_block] noncomputable def b184 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 586) (mulsdXmmM64Effect (π.pc code 586) 8 0 (.rip (π.rel32 code 15))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 39]
    (.letOp (n := 56) (.exec (π.pc code 586) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 586) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 586) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 586) 8 0 (.rip (π.rel32 code 15))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.letOp (n := 57) (.exec (π.pc code 587) (ForAllInputs (DataStorePre (π.pc code 587) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 587) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 587) 6 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[55, 4]
    (cutBlock (π.pc code 588))))

@[cfg_block] noncomputable def b183 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 585)

@[cfg_block] noncomputable def b182 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 584)

@[cfg_block] noncomputable def b181 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 580) (pxorXmmXmmEffect (π.pc code 580) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 580) (fun s => s.RIP = (π.pc code 580)) (pxorXmmXmmEffect (π.pc code 580) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.exec (π.pc code 581) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 581) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 581) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (π.pc code 581) 6 0 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.xmm 0, .mxcsr, .gpr 4] [])) #v[55, 39, 4]
    (.letOp (n := 58) (.out (π.pc code 582) (cmpEaxImm32Effect (π.pc code 582) 0x1dcd6500) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 582) (fun s => s.RIP = (π.pc code 582)) (cmpEaxImm32Effect (π.pc code 582) 0x1dcd6500) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 185, RegMap.args [(0, 0), (4, 4), (12, 12), (13, 13), (19, 58)] 61⟩ ⟨.local 182, RegMap.args [(0, 0), (4, 4), (12, 12), (13, 13), (19, 58)] 61⟩)))))))

@[cfg_block] noncomputable def b180 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 579)

@[cfg_block] noncomputable def b179 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 574) (ForAllInputs (DataStorePre (π.pc code 574) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 574) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 574) 7 (.sib 4 none 0 .none) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 575) (fun s => s.RIP = (π.pc code 575)) (movR32Imm32Effect (π.pc code 575) 5 3 0x40) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 576) (fun s => s.RIP = (π.pc code 576)) (movR32Imm32Effect (π.pc code 576) 5 7 0x7f) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 577) (xorR32R32Effect (π.pc code 577) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 577) (fun s => s.RIP = (π.pc code 577)) (xorR32R32Effect (π.pc code 577) 2 1 1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 130, RegMap.args [(1, 58), (4, 4)] 60⟩))))))

@[cfg_block] noncomputable def b178 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 571) (ForAllInputs (DataStorePre (π.pc code 571) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 571) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 571) 7 (.sib 4 none 0 .none) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 572) (movR32R32Effect (π.pc code 572) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 57) (.exec (π.pc code 572) (fun s => s.RIP = (π.pc code 572)) (movR32R32Effect (π.pc code 572) 3 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 128, RegMap.args [(1, 56), (4, 4), (14, 14)] 58⟩))))

@[cfg_block] noncomputable def b177 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 569) (testR32R32Effect (π.pc code 569) 3 14 14) (EffectPart.reads (.flag .SF) [.gpr 14, .gpr 14] []) (.flag .SF)) #v[14, 14]
    (.letOp (n := 56) (.exec (π.pc code 569) (fun s => s.RIP = (π.pc code 569)) (testR32R32Effect (π.pc code 569) 3 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 179, RegMap.args [(4, 4), (14, 14), (20, 55)] 58⟩ ⟨.local 178, RegMap.args [(4, 4), (14, 14), (20, 55)] 58⟩))))

@[cfg_block] noncomputable def b176 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 565) (leaR32Effect (π.pc code 565) 4 0 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 565) (fun s => s.RIP = (π.pc code 565)) (leaR32Effect (π.pc code 565) 4 0 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 566) (andEaxImm32Effect (π.pc code 566) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 566) (fun s => s.RIP = (π.pc code 566)) (andEaxImm32Effect (π.pc code 566) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 567) (ForAllInputs (DataRmwPre (π.pc code 567) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 567) + BitVec.ofNat 64 5)) 4)) (orMImm8Effect (π.pc code 567) 5 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x1) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 57]
    (.terminate (.br ⟨.local 164, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15)] 60⟩))))))

@[cfg_block] noncomputable def b175 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 561) (addR32R32Effect (π.pc code 561) 2 5 1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 1] []) (.reg (.gpr 5))) #v[5, 1]
    (.letOp (n := 56) (.exec (π.pc code 561) (fun s => s.RIP = (π.pc code 561)) (addR32R32Effect (π.pc code 561) 2 5 1) (Reg.operands [.gpr 5, .gpr 1] [])) #v[5, 1]
    (.letOp (n := 57) (.out (π.pc code 562) (movR32R32Effect (π.pc code 562) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 562) (fun s => s.RIP = (π.pc code 562)) (movR32R32Effect (π.pc code 562) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 563) (xorR32R32Effect (π.pc code 563) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 563) (fun s => s.RIP = (π.pc code 563)) (xorR32R32Effect (π.pc code 563) 3 9 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 157, RegMap.args [(0, 57), (1, 1), (4, 4), (5, 55), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] 61⟩)))))))

@[cfg_block] noncomputable def b174 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 558) (movR32Imm32Effect (π.pc code 558) 6 14 0x1dcd6500) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 558) (fun s => s.RIP = (π.pc code 558)) (movR32Imm32Effect (π.pc code 558) 6 14 0x1dcd6500) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 559) (movR32Imm32Effect (π.pc code 559) 6 11 0x1) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 559) (fun s => s.RIP = (π.pc code 559)) (movR32Imm32Effect (π.pc code 559) 6 11 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 560) (movR32Imm32Effect (π.pc code 560) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 560) (fun s => s.RIP = (π.pc code 560)) (movR32Imm32Effect (π.pc code 560) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 175, RegMap.args [(1, 59), (4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)] 61⟩)))))))

@[cfg_block] noncomputable def b173 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 556) (cmpR32Imm8Effect (π.pc code 556) 4 10 0x24) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.out (π.pc code 556) (cmpR32Imm8Effect (π.pc code 556) 4 10 0x24) (EffectPart.reads (.flag .SF) [.gpr 10] []) (.flag .SF)) #v[10]
    (.letOp (n := 57) (.out (π.pc code 556) (cmpR32Imm8Effect (π.pc code 556) 4 10 0x24) (EffectPart.reads (.flag .OF) [.gpr 10] []) (.flag .OF)) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 556) (fun s => s.RIP = (π.pc code 556)) (cmpR32Imm8Effect (π.pc code 556) 4 10 0x24) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 155, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 174, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b172 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 554) (cmpR32Imm8Effect (π.pc code 554) 4 10 0x1b) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 554) (fun s => s.RIP = (π.pc code 554)) (cmpR32Imm8Effect (π.pc code 554) 4 10 0x1b) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 123, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 173, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b171 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 552) (cmpMImm32Effect (π.pc code 552) 8 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x2a4ae5ff) (EffectPart.reads (.flag .CF) [.gpr 4, .gpr 0] []) (.flag .CF)) #v[4, 0]
    (.letOp (n := 56) (.out (π.pc code 552) (cmpMImm32Effect (π.pc code 552) 8 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x2a4ae5ff) (EffectPart.reads (.flag .ZF) [.gpr 4, .gpr 0] []) (.flag .ZF)) #v[4, 0]
    (.letOp (n := 57) (.exec (π.pc code 552) (ForAllInputs (DataLoadPre (π.pc code 552) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 552) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 552) 8 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x2a4ae5ff) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 173, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56)] 59⟩ ⟨.local 172, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56)] 59⟩)))))

@[cfg_block] noncomputable def b170 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 548) (leaR32Effect (π.pc code 548) 5 0 (.sib 12 none 0 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 548) (fun s => s.RIP = (π.pc code 548)) (leaR32Effect (π.pc code 548) 5 0 (.sib 12 none 0 (.d8 0x2))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 549) (andEaxImm32Effect (π.pc code 549) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 549) (fun s => s.RIP = (π.pc code 549)) (andEaxImm32Effect (π.pc code 549) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 550) (cmpR32R32Effect (π.pc code 550) 3 13 0) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 0] []) (.flag .ZF)) #v[13, 57]
    (.letOp (n := 60) (.exec (π.pc code 550) (fun s => s.RIP = (π.pc code 550)) (cmpR32R32Effect (π.pc code 550) 3 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 172, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩ ⟨.local 171, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩))))))))

@[cfg_block] noncomputable def b169 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 546) (cmpEaxImm32Effect (π.pc code 546) 0x1aa0c609) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 546) (fun s => s.RIP = (π.pc code 546)) (cmpEaxImm32Effect (π.pc code 546) 0x1aa0c609) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 173, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 170, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b168 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 543) (movR32M32LowEffect (π.pc code 543) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 0] []) (.reg (.gpr 0))) #v[4, 0]
    (.letOp (n := 56) (.exec (π.pc code 543) (ForAllInputs (DataLoadPre (π.pc code 543) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 543) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 543) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (.letOp (n := 57) (.out (π.pc code 544) (cmpEaxImm32Effect (π.pc code 544) 0x1aa0c608) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 544) (cmpEaxImm32Effect (π.pc code 544) 0x1aa0c608) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 544) (fun s => s.RIP = (π.pc code 544)) (cmpEaxImm32Effect (π.pc code 544) 0x1aa0c608) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 172, RegMap.args [(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58)] 61⟩ ⟨.local 169, RegMap.args [(0, 55), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58)] 61⟩)))))))

@[cfg_block] noncomputable def b167 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 539) (movR32R32Effect (π.pc code 539) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 539) (fun s => s.RIP = (π.pc code 539)) (movR32R32Effect (π.pc code 539) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 540) (andEaxImm32Effect (π.pc code 540) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 540) (fun s => s.RIP = (π.pc code 540)) (andEaxImm32Effect (π.pc code 540) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 541) (cmpR32R32Effect (π.pc code 541) 3 13 0) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 0] []) (.flag .ZF)) #v[13, 57]
    (.letOp (n := 60) (.exec (π.pc code 541) (fun s => s.RIP = (π.pc code 541)) (cmpR32R32Effect (π.pc code 541) 3 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 172, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩ ⟨.local 168, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩))))))))

@[cfg_block] noncomputable def b166 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 537) (cmpR32Imm8Effect (π.pc code 537) 3 0 0x12) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 537) (fun s => s.RIP = (π.pc code 537)) (cmpR32Imm8Effect (π.pc code 537) 3 0 0x12) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 173, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 167, RegMap.args [(0, 0), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b165 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 533) (movsxdR64R32Effect (π.pc code 533) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 533) (fun s => s.RIP = (π.pc code 533)) (movsxdR64R32Effect (π.pc code 533) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 534) (movR32M32LowEffect (π.pc code 534) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 0] []) (.reg (.gpr 0))) #v[4, 55]
    (.letOp (n := 58) (.exec (π.pc code 534) (ForAllInputs (DataLoadPre (π.pc code 534) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 534) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 534) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 55]
    (.letOp (n := 59) (.out (π.pc code 535) (cmpR32Imm8Effect (π.pc code 535) 3 0 0x11) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 535) (cmpR32Imm8Effect (π.pc code 535) 3 0 0x11) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 535) (fun s => s.RIP = (π.pc code 535)) (cmpR32Imm8Effect (π.pc code 535) 3 0 0x11) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 172, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60)] 63⟩ ⟨.local 166, RegMap.args [(0, 57), (4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60)] 63⟩)))))))))

@[cfg_block] noncomputable def b164 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 531) (cmpR32R32Effect (π.pc code 531) 3 12 13) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 13] []) (.flag .ZF)) #v[12, 13]
    (.letOp (n := 56) (.exec (π.pc code 531) (fun s => s.RIP = (π.pc code 531)) (cmpR32R32Effect (π.pc code 531) 3 12 13) (Reg.operands [.gpr 12, .gpr 13] [])) #v[12, 13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 172, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 165, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b163 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 528) (movsxdR64R32Effect (π.pc code 528) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 528) (fun s => s.RIP = (π.pc code 528)) (movsxdR64R32Effect (π.pc code 528) 3 13 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.exec (π.pc code 529) (ForAllInputs (DataStorePre (π.pc code 529) (fun s => AddrMode.addr (.sib 4 (some 13) 2 (.d8 0x60)) s ((π.pc code 529) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 529) 9 (.sib 4 (some 13) 2 (.d8 0x60))) (Reg.operands [.gpr 9, .gpr 4, .gpr 13] [])) #v[9, 4, 55]
    (.letOp (n := 58) (.out (π.pc code 530) (movR32R32Effect (π.pc code 530) 3 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 530) (fun s => s.RIP = (π.pc code 530)) (movR32R32Effect (π.pc code 530) 3 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 164, RegMap.args [(0, 0), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 58), (15, 15)] 60⟩))))))

@[cfg_block] noncomputable def b162 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 524) (leaR32Effect (π.pc code 524) 4 0 (.base 13 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 524) (fun s => s.RIP = (π.pc code 524)) (leaR32Effect (π.pc code 524) 4 0 (.base 13 (.d8 0x1))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 525) (andEaxImm32Effect (π.pc code 525) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 525) (fun s => s.RIP = (π.pc code 525)) (andEaxImm32Effect (π.pc code 525) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 526) (cmpR32R32Effect (π.pc code 526) 3 0 12) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 12] []) (.flag .ZF)) #v[57, 12]
    (.letOp (n := 60) (.exec (π.pc code 526) (fun s => s.RIP = (π.pc code 526)) (cmpR32R32Effect (π.pc code 526) 3 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[57, 12]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 176, RegMap.args [(0, 57), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩ ⟨.local 163, RegMap.args [(0, 57), (4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 59)] 62⟩))))))))

@[cfg_block] noncomputable def b161 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 522) (testR32R32Effect (π.pc code 522) 3 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[9, 9]
    (.letOp (n := 56) (.exec (π.pc code 522) (fun s => s.RIP = (π.pc code 522)) (testR32R32Effect (π.pc code 522) 3 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[9, 9]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 164, RegMap.args [(4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 162, RegMap.args [(4, 4), (5, 5), (9, 9), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b160 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 517) (andR32Imm32Effect (π.pc code 517) 7 15 0x7ff) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 517) (fun s => s.RIP = (π.pc code 517)) (andR32Imm32Effect (π.pc code 517) 7 15 0x7ff) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 518) (subR32Imm8Effect (π.pc code 518) 4 10 0x9) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 518) (fun s => s.RIP = (π.pc code 518)) (subR32Imm8Effect (π.pc code 518) 4 10 0x9) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.out (π.pc code 519) (movR32R32Effect (π.pc code 519) 3 12 15) (EffectPart.reads (.reg (.gpr 12)) [.gpr 15] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 519) (fun s => s.RIP = (π.pc code 519)) (movR32R32Effect (π.pc code 519) 3 12 15) (Reg.operands [.gpr 15] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 520) (leaR32Effect (π.pc code 520) 4 15 (.base 15 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 520) (fun s => s.RIP = (π.pc code 520)) (leaR32Effect (π.pc code 520) 4 15 (.base 15 (.d8 0x1))) (Reg.operands [.gpr 15] [])) #v[55]
    (.terminate (.br ⟨.local 156, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 61)] 63⟩)))))))))

@[cfg_block] noncomputable def b159 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 515) (testR32R32Effect (π.pc code 515) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 56) (.exec (π.pc code 515) (fun s => s.RIP = (π.pc code 515)) (testR32R32Effect (π.pc code 515) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 156, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 160, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b158 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 504) (movsxdR64R32Effect (π.pc code 504) 3 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 504) (fun s => s.RIP = (π.pc code 504)) (movsxdR64R32Effect (π.pc code 504) 3 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 505) (movR32M32LowEffect (π.pc code 505) 2 (.sib 4 (some 7) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4, .gpr 7] []) (.reg (.gpr 2))) #v[4, 55]
    (.letOp (n := 58) (.exec (π.pc code 505) (ForAllInputs (DataLoadPre (π.pc code 505) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x60)) s ((π.pc code 505) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 505) 2 (.sib 4 (some 7) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 7] [])) #v[4, 55]
    (.letOp (n := 59) (.out (π.pc code 506) (movR32R32Effect (π.pc code 506) 2 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 506) (fun s => s.RIP = (π.pc code 506)) (movR32R32Effect (π.pc code 506) 2 6 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 507) (andR32R32Effect (π.pc code 507) 3 2 11) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 11] []) (.reg (.gpr 2))) #v[57, 11]
    (.letOp (n := 62) (.exec (π.pc code 507) (fun s => s.RIP = (π.pc code 507)) (andR32R32Effect (π.pc code 507) 3 2 11) (Reg.operands [.gpr 2, .gpr 11] [])) #v[57, 11]
    (.letOp (n := 63) (.out (π.pc code 508) (imulR32R32Effect (π.pc code 508) 4 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 14] []) (.reg (.gpr 2))) #v[61, 14]
    (.letOp (n := 64) (.exec (π.pc code 508) (fun s => s.RIP = (π.pc code 508)) (imulR32R32Effect (π.pc code 508) 4 2 14) (Reg.operands [.gpr 2, .gpr 14] [])) #v[61, 14]
    (.letOp (n := 65) (.out (π.pc code 509) (shrR32ClEffect (π.pc code 509) 2 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[59, 1]
    (.letOp (n := 66) (.exec (π.pc code 509) (fun s => s.RIP = (π.pc code 509)) (shrR32ClEffect (π.pc code 509) 2 6) (Reg.operands [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59, 1]
    (.letOp (n := 67) (.out (π.pc code 510) (addR32R32Effect (π.pc code 510) 3 6 9) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 9] []) (.reg (.gpr 6))) #v[65, 9]
    (.letOp (n := 68) (.exec (π.pc code 510) (fun s => s.RIP = (π.pc code 510)) (addR32R32Effect (π.pc code 510) 3 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[65, 9]
    (.letOp (n := 69) (.exec (π.pc code 511) (ForAllInputs (DataStorePre (π.pc code 511) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x60)) s ((π.pc code 511) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 511) 6 (.sib 4 (some 7) 2 (.d8 0x60))) (Reg.operands [.gpr 6, .gpr 4, .gpr 7] [])) #v[67, 4, 55]
    (.letOp (n := 70) (.out (π.pc code 512) (movR32R32Effect (π.pc code 512) 3 9 2) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[63]
    (.letOp (n := 71) (.exec (π.pc code 512) (fun s => s.RIP = (π.pc code 512)) (movR32R32Effect (π.pc code 512) 3 9 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 72) (.out (π.pc code 513) (cmpR32R32Effect (π.pc code 513) 3 0 12) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 12] []) (.flag .ZF)) #v[0, 12]
    (.letOp (n := 73) (.exec (π.pc code 513) (fun s => s.RIP = (π.pc code 513)) (cmpR32R32Effect (π.pc code 513) 3 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[0, 12]
    (.letOp (n := 74) (.pure (condOp 5)) #v[72]
    (.terminate (.condBr (Fin.last 74) ⟨.local 156, RegMap.args [(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 70), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 72)] 75⟩ ⟨.local 159, RegMap.args [(0, 0), (1, 1), (2, 63), (4, 4), (5, 5), (6, 67), (7, 55), (9, 70), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 72)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b157 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 502) (cmpR32R32Effect (π.pc code 502) 3 0 13) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[0, 13]
    (.letOp (n := 56) (.exec (π.pc code 502) (fun s => s.RIP = (π.pc code 502)) (cmpR32R32Effect (π.pc code 502) 3 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[0, 13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 161, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 158, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b156 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 500) (addR32Imm8Effect (π.pc code 500) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 500) (fun s => s.RIP = (π.pc code 500)) (addR32Imm8Effect (π.pc code 500) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 501) (andEaxImm32Effect (π.pc code 501) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 501) (fun s => s.RIP = (π.pc code 501)) (andEaxImm32Effect (π.pc code 501) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 157, RegMap.args [(0, 57), (1, 1), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15)] 59⟩)))))

@[cfg_block] noncomputable def b155 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 496) (movR32Imm32Effect (π.pc code 496) 6 14 0x1dcd65) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 496) (fun s => s.RIP = (π.pc code 496)) (movR32Imm32Effect (π.pc code 496) 6 14 0x1dcd65) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 497) (movR32Imm32Effect (π.pc code 497) 6 11 0x1ff) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 497) (fun s => s.RIP = (π.pc code 497)) (movR32Imm32Effect (π.pc code 497) 6 11 0x1ff) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 498) (movR32Imm32Effect (π.pc code 498) 5 1 0x9) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 498) (fun s => s.RIP = (π.pc code 498)) (movR32Imm32Effect (π.pc code 498) 5 1 0x9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 175, RegMap.args [(1, 59), (4, 4), (5, 5), (10, 10), (11, 57), (12, 12), (13, 13), (14, 55), (15, 15)] 61⟩)))))))

@[cfg_block] noncomputable def b154 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 490) (addR32Imm8Effect (π.pc code 490) 4 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 490) (fun s => s.RIP = (π.pc code 490)) (addR32Imm8Effect (π.pc code 490) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 491) (andR32Imm32Effect (π.pc code 491) 7 13 0x7ff) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 491) (fun s => s.RIP = (π.pc code 491)) (andR32Imm32Effect (π.pc code 491) 7 13 0x7ff) (Reg.operands [.gpr 13] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 492) (leaR32Effect (π.pc code 492) 4 2 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 492) (fun s => s.RIP = (π.pc code 492)) (leaR32Effect (π.pc code 492) 4 2 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 493) (movsxdR64R32Effect (π.pc code 493) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 493) (fun s => s.RIP = (π.pc code 493)) (movsxdR64R32Effect (π.pc code 493) 3 2 2) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 494) (ForAllInputs (DataStorePre (π.pc code 494) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x60)) s ((π.pc code 494) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 494) 8 (.sib 4 (some 2) 2 (.d8 0x60)) 0x0) (Reg.operands [.gpr 4, .gpr 2] [])) #v[4, 61]
    (.terminate (.br ⟨.local 126, RegMap.args [(0, 0), (2, 61), (4, 4), (13, 57)] 64⟩))))))))))

@[cfg_block] noncomputable def b153 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 484) (addR32Imm8Effect (π.pc code 484) 4 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 484) (fun s => s.RIP = (π.pc code 484)) (addR32Imm8Effect (π.pc code 484) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 485) (andR32Imm32Effect (π.pc code 485) 7 13 0x7ff) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 485) (fun s => s.RIP = (π.pc code 485)) (andR32Imm32Effect (π.pc code 485) 7 13 0x7ff) (Reg.operands [.gpr 13] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 486) (leaR32Effect (π.pc code 486) 4 0 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 486) (fun s => s.RIP = (π.pc code 486)) (leaR32Effect (π.pc code 486) 4 0 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 487) (cdqeEffect (π.pc code 487) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 487) (fun s => s.RIP = (π.pc code 487)) (cdqeEffect (π.pc code 487) 2) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 488) (ForAllInputs (DataStorePre (π.pc code 488) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 488) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 488) 8 (.sib 4 (some 0) 2 (.d8 0x60)) 0x0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 61]
    (.terminate (.br ⟨.local 125, RegMap.args [(0, 61), (4, 4), (13, 57), (15, 15)] 64⟩))))))))))

@[cfg_block] noncomputable def b152 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 478) (movR32R32Effect (π.pc code 478) 3 13 15) (EffectPart.reads (.reg (.gpr 13)) [.gpr 15] []) (.reg (.gpr 13))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 478) (fun s => s.RIP = (π.pc code 478)) (movR32R32Effect (π.pc code 478) 3 13 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 479) (andR32Imm32Effect (π.pc code 479) 7 13 0x7ff) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 479) (fun s => s.RIP = (π.pc code 479)) (andR32Imm32Effect (π.pc code 479) 7 13 0x7ff) (Reg.operands [.gpr 13] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 480) (leaR32Effect (π.pc code 480) 4 0 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 480) (fun s => s.RIP = (π.pc code 480)) (leaR32Effect (π.pc code 480) 4 0 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 481) (cdqeEffect (π.pc code 481) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 481) (fun s => s.RIP = (π.pc code 481)) (cdqeEffect (π.pc code 481) 2) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 482) (ForAllInputs (DataStorePre (π.pc code 482) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 482) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 482) 8 (.sib 4 (some 0) 2 (.d8 0x60)) 0x0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 61]
    (.terminate (.br ⟨.local 124, RegMap.args [(0, 61), (4, 4), (12, 12), (13, 57), (15, 15)] 64⟩))))))))))

@[cfg_block] noncomputable def b151 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 475) (popR64Effect (π.pc code 475) 1 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 475) (popR64Effect (π.pc code 475) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 475) (ForAllInputs (DataPopPre (π.pc code 475))) (popR64Effect (π.pc code 475) 1 0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 476) (popR64Effect (π.pc code 476) 1 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 476) (popR64Effect (π.pc code 476) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 476) (ForAllInputs (DataPopPre (π.pc code 476))) (popR64Effect (π.pc code 476) 1 2) (Reg.operands [.gpr 4] [])) #v[56]
    (.terminate (.br ⟨.local 75, RegMap.args [(0, 55), (1, 1), (2, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b150 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 472) (fun s => s.RIP = (π.pc code 472)) (subR64Imm8Effect (π.pc code 472) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 473) (fun s => s.RIP = (π.pc code 473)) (movR32R32Effect (π.pc code 473) 2 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (cutBlock (π.pc code 474)))

@[cfg_block] noncomputable def b149 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 471)

@[cfg_block] noncomputable def b148 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 468) (ForAllInputs (DataLoadPre (π.pc code 468) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 468) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 468) 3 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 469) (ForAllInputs (DataLoadPre (π.pc code 469) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 469) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 469) 0 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 4] [])) #v[4]
    (cutBlock (π.pc code 470)))

@[cfg_block] noncomputable def b147 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 467)

@[cfg_block] noncomputable def b146 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 466)

@[cfg_block] noncomputable def b145 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 465)

@[cfg_block] noncomputable def b144 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 148, RegMap.args (entryMap (live 144)) 55⟩)

@[cfg_block] noncomputable def b143 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 460) (movR32Imm32Effect (π.pc code 460) 5 0 0x40) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 460) (fun s => s.RIP = (π.pc code 460)) (movR32Imm32Effect (π.pc code 460) 5 0 0x40) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 461) (subR32R32Effect (π.pc code 461) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 461) (fun s => s.RIP = (π.pc code 461)) (subR32R32Effect (π.pc code 461) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 462) (cmpR32Imm8Effect (π.pc code 462) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 462) (cmpR32Imm8Effect (π.pc code 462) 3 0 0x1) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[57]
    (.letOp (n := 61) (.out (π.pc code 462) (cmpR32Imm8Effect (π.pc code 462) 3 0 0x1) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 462) (fun s => s.RIP = (π.pc code 462)) (cmpR32Imm8Effect (π.pc code 462) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 187, RegMap.args [(0, 57), (1, 1), (4, 4), (19, 59), (20, 60), (21, 61)] 64⟩ ⟨.local 144, RegMap.args [(0, 57), (1, 1), (4, 4), (19, 59), (20, 60), (21, 61)] 64⟩))))))))))

@[cfg_block] noncomputable def b142 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 459)

@[cfg_block] noncomputable def b141 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 454) (pxorXmmXmmEffect (π.pc code 454) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 454) (fun s => s.RIP = (π.pc code 454)) (pxorXmmXmmEffect (π.pc code 454) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 455) (cvtsi2sdXmmM32Effect (π.pc code 455) 6 0 (.sib 4 none 0 (.d8 0x54))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[55, 39, 4]
    (.letOp (n := 58) (.out (π.pc code 455) (cvtsi2sdXmmM32Effect (π.pc code 455) 6 0 (.sib 4 none 0 (.d8 0x54))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 4] []) (.reg (.xmm 0))) #v[55, 39, 4]
    (.letOp (n := 59) (.exec (π.pc code 455) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 455) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 455) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (π.pc code 455) 6 0 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.xmm 0, .mxcsr, .gpr 4] [])) #v[55, 39, 4]
    (.letOp (n := 60) (.out (π.pc code 456) (mulsdXmmM64Effect (π.pc code 456) 8 0 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[58, 57]
    (.letOp (n := 61) (.exec (π.pc code 456) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 456) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 456) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 456) 8 0 (.rip (π.rel32 code 14))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[58, 57]
    (.letOp (n := 62) (.exec (π.pc code 457) (ForAllInputs (DataStorePre (π.pc code 457) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 457) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 457) 6 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[60, 4]
    (cutBlock (π.pc code 458)))))))))

@[cfg_block] noncomputable def b140 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 453)

@[cfg_block] noncomputable def b139 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 452)

@[cfg_block] noncomputable def b138 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 448) (leaR32Effect (π.pc code 448) 5 0 (.sib 12 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 448) (fun s => s.RIP = (π.pc code 448)) (leaR32Effect (π.pc code 448) 5 0 (.sib 12 none 0 (.d8 0x4))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 449) (andEaxImm32Effect (π.pc code 449) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 449) (fun s => s.RIP = (π.pc code 449)) (andEaxImm32Effect (π.pc code 449) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 450) (cmpR32R32Effect (π.pc code 450) 3 0 13) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 450) (fun s => s.RIP = (π.pc code 450)) (cmpR32R32Effect (π.pc code 450) 3 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 142, RegMap.args [(0, 57), (12, 12), (13, 13), (19, 59)] 62⟩ ⟨.local 139, RegMap.args [(0, 57), (12, 12), (13, 13), (19, 59)] 62⟩))))))))

@[cfg_block] noncomputable def b137 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 446) (testR32R32Effect (π.pc code 446) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 446) (fun s => s.RIP = (π.pc code 446)) (testR32R32Effect (π.pc code 446) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 140, RegMap.args [(0, 0), (12, 12), (13, 13), (19, 55)] 58⟩ ⟨.local 138, RegMap.args [(0, 0), (12, 12), (13, 13), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b136 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 443) (movR32M32LowEffect (π.pc code 443) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 0] []) (.reg (.gpr 0))) #v[4, 0]
    (.letOp (n := 56) (.exec (π.pc code 443) (ForAllInputs (DataLoadPre (π.pc code 443) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 443) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 443) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (.letOp (n := 57) (.out (π.pc code 444) (cmpEaxImm32Effect (π.pc code 444) 0x1dcd64ff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 444) (cmpEaxImm32Effect (π.pc code 444) 0x1dcd64ff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 444) (fun s => s.RIP = (π.pc code 444)) (cmpEaxImm32Effect (π.pc code 444) 0x1dcd64ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 181, RegMap.args [(0, 55), (4, 4), (12, 12), (13, 13), (16, 57), (19, 58), (23, 23), (39, 39)] 61⟩ ⟨.local 137, RegMap.args [(0, 55), (4, 4), (12, 12), (13, 13), (16, 57), (19, 58), (23, 23), (39, 39)] 61⟩)))))))

@[cfg_block] noncomputable def b135 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 439) (leaR32Effect (π.pc code 439) 5 0 (.sib 12 none 0 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 439) (fun s => s.RIP = (π.pc code 439)) (leaR32Effect (π.pc code 439) 5 0 (.sib 12 none 0 (.d8 0x3))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 440) (andEaxImm32Effect (π.pc code 440) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 440) (fun s => s.RIP = (π.pc code 440)) (andEaxImm32Effect (π.pc code 440) 0x7ff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 441) (cmpR32R32Effect (π.pc code 441) 3 0 13) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 13] []) (.flag .ZF)) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 441) (fun s => s.RIP = (π.pc code 441)) (cmpR32R32Effect (π.pc code 441) 3 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 145, RegMap.args [(0, 57), (4, 4), (12, 12), (13, 13), (19, 59), (23, 23), (39, 39)] 62⟩ ⟨.local 136, RegMap.args [(0, 57), (4, 4), (12, 12), (13, 13), (19, 59), (23, 23), (39, 39)] 62⟩))))))))

@[cfg_block] noncomputable def b134 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 438)

@[cfg_block] noncomputable def b133 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 434) (ForAllInputs (DataStorePre (π.pc code 434) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 434) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 434) 6 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[23, 4]
    (.letOp (n := 56) (.exec (π.pc code 435) (X87Guard false (ForAllInputs (DataLoadPre (π.pc code 435) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 435) + BitVec.ofNat 64 4)) 8))) (fld64Effect (π.pc code 435) 4 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 57) (.exec (π.pc code 436) (fun s => s.RIP = (π.pc code 436)) (subR64Imm8Effect (π.pc code 436) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (cutBlock (π.pc code 437))))

@[cfg_block] noncomputable def b132 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 431) (ForAllInputs (DataLoadPre (π.pc code 431) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 431) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 431) 8 0 (.rip (π.rel32 code 13))) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.exec (π.pc code 432) (fun s => s.RIP = (π.pc code 432)) (movR32R32Effect (π.pc code 432) 2 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (cutBlock (π.pc code 433)))

@[cfg_block] noncomputable def b131 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 430)

@[cfg_block] noncomputable def b130 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 427) (ForAllInputs (DataLoadPre (π.pc code 427) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 427) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 427) 8 0 (.rip (π.rel32 code 12))) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.exec (π.pc code 428) (ForAllInputs (DataStorePre (π.pc code 428) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 428) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 428) 1 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (cutBlock (π.pc code 429)))

@[cfg_block] noncomputable def b129 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 422) (movR32Imm32Effect (π.pc code 422) 5 0 0x40) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 422) (fun s => s.RIP = (π.pc code 422)) (movR32Imm32Effect (π.pc code 422) 5 0 0x40) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 423) (movR32Imm32Effect (π.pc code 423) 5 7 0x7f) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 423) (fun s => s.RIP = (π.pc code 423)) (movR32Imm32Effect (π.pc code 423) 5 7 0x7f) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 424) (subR32R32Effect (π.pc code 424) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[55, 1]
    (.letOp (n := 60) (.exec (π.pc code 424) (fun s => s.RIP = (π.pc code 424)) (subR32R32Effect (π.pc code 424) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 61) (.exec (π.pc code 425) (fun s => s.RIP = (π.pc code 425)) (subR32R32Effect (π.pc code 425) 2 7 1) (Reg.operands [.gpr 7, .gpr 1] [])) #v[57, 1]
    (.letOp (n := 62) (.exec (π.pc code 426) (fun s => s.RIP = (π.pc code 426)) (movR32R32Effect (π.pc code 426) 2 3 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.terminate (.br ⟨.local 130, RegMap.args [(0, 59), (1, 1), (4, 4)] 63⟩)))))))))

@[cfg_block] noncomputable def b128 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 420) (cmpR32Imm8Effect (π.pc code 420) 3 1 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 420) (cmpR32Imm8Effect (π.pc code 420) 3 1 0x3f) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 57) (.out (π.pc code 420) (cmpR32Imm8Effect (π.pc code 420) 3 1 0x3f) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 420) (fun s => s.RIP = (π.pc code 420)) (cmpR32Imm8Effect (π.pc code 420) 3 1 0x3f) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 180, RegMap.args [(1, 1), (4, 4), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 129, RegMap.args [(1, 1), (4, 4), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b127 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 419) (ForAllInputs (DataStorePre (π.pc code 419) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 419) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 419) 7 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 128, RegMap.args [(1, 1), (4, 4)] 56⟩))

@[cfg_block] noncomputable def b126 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 417) (ForAllInputs (DataLoadPre (π.pc code 417) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 417) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 417) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (cutBlock (π.pc code 418))

@[cfg_block] noncomputable def b125 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 415) (ForAllInputs (DataLoadPre (π.pc code 415) (fun s => AddrMode.addr (.sib 4 (some 15) 2 (.d8 0x60)) s ((π.pc code 415) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 415) 0 (.sib 4 (some 15) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (cutBlock (π.pc code 416))

@[cfg_block] noncomputable def b124 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 410) (movsxdR64R32Effect (π.pc code 410) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 410) (fun s => s.RIP = (π.pc code 410)) (movsxdR64R32Effect (π.pc code 410) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 411) (fun s => s.RIP = (π.pc code 411)) (andR32Imm32Effect (π.pc code 411) 7 15 0x7ff) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 58) (.out (π.pc code 412) (movR32M32LowEffect (π.pc code 412) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 0] []) (.reg (.gpr 0))) #v[4, 55]
    (.letOp (n := 59) (.exec (π.pc code 412) (ForAllInputs (DataLoadPre (π.pc code 412) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 412) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 412) 0 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 55]
    (.letOp (n := 60) (.exec (π.pc code 413) (ForAllInputs (DataStorePre (π.pc code 413) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 413) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 413) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[58, 4]
    (cutBlock (π.pc code 414)))))))

@[cfg_block] noncomputable def b123 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 408) (cmpR32R32Effect (π.pc code 408) 3 12 13) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 13] []) (.flag .ZF)) #v[12, 13]
    (.letOp (n := 56) (.exec (π.pc code 408) (fun s => s.RIP = (π.pc code 408)) (cmpR32R32Effect (π.pc code 408) 3 12 13) (Reg.operands [.gpr 12, .gpr 13] [])) #v[12, 13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 152, RegMap.args [(4, 4), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 124, RegMap.args [(4, 4), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b122 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 400) (leaR32Effect (π.pc code 400) 3 1 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 400) (fun s => s.RIP = (π.pc code 400)) (leaR32Effect (π.pc code 400) 3 1 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 401) (movsxdR64R32Effect (π.pc code 401) 3 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 401) (fun s => s.RIP = (π.pc code 401)) (movsxdR64R32Effect (π.pc code 401) 3 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 402) (movR32R32Effect (π.pc code 402) 3 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 402) (fun s => s.RIP = (π.pc code 402)) (movR32R32Effect (π.pc code 402) 3 13 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 403) (andR32Imm32Effect (π.pc code 403) 6 1 0x7ff) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 403) (fun s => s.RIP = (π.pc code 403)) (andR32Imm32Effect (π.pc code 403) 6 1 0x7ff) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 404) (movR32M32LowEffect (π.pc code 404) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4, .gpr 1] []) (.reg (.gpr 6))) #v[4, 61]
    (.letOp (n := 64) (.exec (π.pc code 404) (ForAllInputs (DataLoadPre (π.pc code 404) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 404) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 404) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 1] [])) #v[4, 61]
    (.letOp (n := 65) (.out (π.pc code 405) (orR32M32Effect (π.pc code 405) 4 6 (.sib 4 (some 7) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 4, .gpr 7] []) (.reg (.gpr 6))) #v[63, 4, 57]
    (.letOp (n := 66) (.exec (π.pc code 405) (ForAllInputs (DataLoadPre (π.pc code 405) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x60)) s ((π.pc code 405) + BitVec.ofNat 64 4)) 4)) (orR32M32Effect (π.pc code 405) 4 6 (.sib 4 (some 7) 2 (.d8 0x60))) (Reg.operands [.gpr 6, .gpr 4, .gpr 7] [])) #v[63, 4, 57]
    (.letOp (n := 67) (.exec (π.pc code 406) (ForAllInputs (DataStorePre (π.pc code 406) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 406) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 406) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 6, .gpr 4, .gpr 1] [])) #v[65, 4, 61]
    (.terminate (.br ⟨.local 118, RegMap.args [(0, 0), (1, 61), (2, 2), (4, 4), (5, 5), (6, 65), (7, 57), (10, 10), (11, 11), (12, 12), (13, 59)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b121 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 398) (leaR32Effect (π.pc code 398) 5 15 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 12] []) (.reg (.gpr 15))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 398) (fun s => s.RIP = (π.pc code 398)) (leaR32Effect (π.pc code 398) 5 15 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 164, RegMap.args [(4, 4), (5, 5), (10, 10), (12, 12), (13, 13), (15, 55)] 57⟩)))

@[cfg_block] noncomputable def b120 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 396) (cmpR32Imm8Effect (π.pc code 396) 4 10 0x1b) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 396) (fun s => s.RIP = (π.pc code 396)) (cmpR32Imm8Effect (π.pc code 396) 4 10 0x1b) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 114, RegMap.args [(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩ ⟨.local 121, RegMap.args [(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b119 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 394) (cmpR32Imm8Effect (π.pc code 394) 4 10 0x1a) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.out (π.pc code 394) (cmpR32Imm8Effect (π.pc code 394) 4 10 0x1a) (EffectPart.reads (.flag .SF) [.gpr 10] []) (.flag .SF)) #v[10]
    (.letOp (n := 57) (.out (π.pc code 394) (cmpR32Imm8Effect (π.pc code 394) 4 10 0x1a) (EffectPart.reads (.flag .OF) [.gpr 10] []) (.flag .OF)) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 394) (fun s => s.RIP = (π.pc code 394)) (cmpR32Imm8Effect (π.pc code 394) 4 10 0x1a) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 115, RegMap.args [(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 120, RegMap.args [(4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b118 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 392) (movsxdR64R32Effect (π.pc code 392) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 392) (fun s => s.RIP = (π.pc code 392)) (movsxdR64R32Effect (π.pc code 392) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 393) (ForAllInputs (DataStorePre (π.pc code 393) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x60)) s ((π.pc code 393) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 393) 0 (.sib 4 (some 2) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 2] [])) #v[0, 4, 55]
    (.terminate (.br ⟨.local 119, RegMap.args [(0, 0), (2, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13)] 58⟩))))

@[cfg_block] noncomputable def b117 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 387) (subR32Imm8Effect (π.pc code 387) 4 12 0x1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 387) (fun s => s.RIP = (π.pc code 387)) (subR32Imm8Effect (π.pc code 387) 4 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 388) (addR32Imm8Effect (π.pc code 388) 4 10 0x9) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 388) (fun s => s.RIP = (π.pc code 388)) (addR32Imm8Effect (π.pc code 388) 4 10 0x9) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.out (π.pc code 389) (andR32Imm32Effect (π.pc code 389) 7 12 0x7ff) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 389) (fun s => s.RIP = (π.pc code 389)) (andR32Imm32Effect (π.pc code 389) 7 12 0x7ff) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 390) (cmpR32R32Effect (π.pc code 390) 3 13 12) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 12] []) (.flag .ZF)) #v[13, 59]
    (.letOp (n := 62) (.exec (π.pc code 390) (fun s => s.RIP = (π.pc code 390)) (cmpR32R32Effect (π.pc code 390) 3 13 12) (Reg.operands [.gpr 13, .gpr 12] [])) #v[13, 59]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 122, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 59), (13, 13), (19, 61)] 64⟩ ⟨.local 118, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (10, 57), (11, 11), (12, 59), (13, 13), (19, 61)] 64⟩))))))))))

@[cfg_block] noncomputable def b116 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 382) (movR32R32Effect (π.pc code 382) 3 7 9) (EffectPart.reads (.reg (.gpr 7)) [.gpr 9] []) (.reg (.gpr 7))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 382) (fun s => s.RIP = (π.pc code 382)) (movR32R32Effect (π.pc code 382) 3 7 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 383) (subR32Imm8Effect (π.pc code 383) 3 5 0x1d) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 383) (fun s => s.RIP = (π.pc code 383)) (subR32Imm8Effect (π.pc code 383) 3 5 0x1d) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 384) (xorR32R32Effect (π.pc code 384) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 384) (fun s => s.RIP = (π.pc code 384)) (xorR32R32Effect (π.pc code 384) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 385) (andR32Imm32Effect (π.pc code 385) 6 7 0x7ff) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 385) (fun s => s.RIP = (π.pc code 385)) (andR32Imm32Effect (π.pc code 385) 6 7 0x7ff) (Reg.operands [.gpr 7] [])) #v[55]
    (.terminate (.br ⟨.local 106, RegMap.args [(0, 59), (4, 4), (5, 57), (7, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] 63⟩)))))))))

@[cfg_block] noncomputable def b115 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 381) (leaR32Effect (π.pc code 381) 4 9 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 13] []) (.reg (.gpr 9))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 381) (fun s => s.RIP = (π.pc code 381)) (leaR32Effect (π.pc code 381) 4 9 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 116, RegMap.args [(4, 4), (5, 5), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13)] 57⟩)))

@[cfg_block] noncomputable def b114 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 378) (movsxdR64R32Effect (π.pc code 378) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 378) (fun s => s.RIP = (π.pc code 378)) (movsxdR64R32Effect (π.pc code 378) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 379) (cmpMImm8Effect (π.pc code 379) 5 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x11) (EffectPart.reads (.flag .CF) [.gpr 4, .gpr 0] []) (.flag .CF)) #v[4, 55]
    (.letOp (n := 58) (.out (π.pc code 379) (cmpMImm8Effect (π.pc code 379) 5 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x11) (EffectPart.reads (.flag .ZF) [.gpr 4, .gpr 0] []) (.flag .ZF)) #v[4, 55]
    (.letOp (n := 59) (.exec (π.pc code 379) (ForAllInputs (DataLoadPre (π.pc code 379) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 379) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 379) 5 32 (.sib 4 (some 0) 2 (.d8 0x60)) 0x11) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 121, RegMap.args [(0, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (16, 57), (19, 58)] 61⟩ ⟨.local 115, RegMap.args [(0, 55), (4, 4), (5, 5), (10, 10), (11, 11), (12, 12), (13, 13), (16, 57), (19, 58)] 61⟩)))))))

@[cfg_block] noncomputable def b113 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 376) (cmpR32Imm8Effect (π.pc code 376) 4 10 0x1a) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.out (π.pc code 376) (cmpR32Imm8Effect (π.pc code 376) 4 10 0x1a) (EffectPart.reads (.flag .SF) [.gpr 10] []) (.flag .SF)) #v[10]
    (.letOp (n := 57) (.out (π.pc code 376) (cmpR32Imm8Effect (π.pc code 376) 4 10 0x1a) (EffectPart.reads (.flag .OF) [.gpr 10] []) (.flag .OF)) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 376) (fun s => s.RIP = (π.pc code 376)) (cmpR32Imm8Effect (π.pc code 376) 4 10 0x1a) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 116, RegMap.args [(4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 114, RegMap.args [(4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b112 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 374) (testR32R32Effect (π.pc code 374) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 374) (fun s => s.RIP = (π.pc code 374)) (testR32R32Effect (π.pc code 374) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 117, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩ ⟨.local 113, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b111 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 372) (movR32R32Effect (π.pc code 372) 2 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 372) (fun s => s.RIP = (π.pc code 372)) (movR32R32Effect (π.pc code 372) 2 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 106, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] 57⟩)))

@[cfg_block] noncomputable def b110 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 368) (movR32R32Effect (π.pc code 368) 3 13 7) (EffectPart.reads (.reg (.gpr 13)) [.gpr 7] []) (.reg (.gpr 13))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 368) (fun s => s.RIP = (π.pc code 368)) (movR32R32Effect (π.pc code 368) 3 13 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 369) (leaR32Effect (π.pc code 369) 4 9 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 369) (fun s => s.RIP = (π.pc code 369)) (leaR32Effect (π.pc code 369) 4 9 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 370) (movR32R32Effect (π.pc code 370) 2 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 370) (fun s => s.RIP = (π.pc code 370)) (movR32R32Effect (π.pc code 370) 2 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 106, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (7, 59), (9, 57), (10, 10), (11, 11), (12, 12), (13, 55)] 61⟩)))))))

@[cfg_block] noncomputable def b109 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 364) (leaR32Effect (π.pc code 364) 3 1 (.base 7 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 364) (fun s => s.RIP = (π.pc code 364)) (leaR32Effect (π.pc code 364) 3 1 (.base 7 (.d8 0xff))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 365) (andR32Imm32Effect (π.pc code 365) 6 1 0x7ff) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 365) (fun s => s.RIP = (π.pc code 365)) (andR32Imm32Effect (π.pc code 365) 6 1 0x7ff) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 366) (testR32R32Effect (π.pc code 366) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 60) (.exec (π.pc code 366) (fun s => s.RIP = (π.pc code 366)) (testR32R32Effect (π.pc code 366) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 111, RegMap.args [(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 59)] 62⟩ ⟨.local 110, RegMap.args [(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 59)] 62⟩))))))))

@[cfg_block] noncomputable def b108 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 362) (cmpR32R32Effect (π.pc code 362) 3 7 12) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 12] []) (.flag .ZF)) #v[7, 12]
    (.letOp (n := 56) (.exec (π.pc code 362) (fun s => s.RIP = (π.pc code 362)) (cmpR32R32Effect (π.pc code 362) 3 7 12) (Reg.operands [.gpr 7, .gpr 12] [])) #v[7, 12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 112, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩ ⟨.local 109, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b107 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 353) (movR64R64Effect (π.pc code 353) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 353) (fun s => s.RIP = (π.pc code 353)) (movR64R64Effect (π.pc code 353) 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 354) (shrR64Effect (π.pc code 354) 4 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 354) (fun s => s.RIP = (π.pc code 354)) (shrR64Effect (π.pc code 354) 4 2 9) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 355) (movR64R64Effect (π.pc code 355) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 355) (fun s => s.RIP = (π.pc code 355)) (movR64R64Effect (π.pc code 355) 0 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 356) (mulR64Effect (π.pc code 356) 11) (EffectPart.reads (.reg (.gpr 2)) [.gpr 11, .gpr 0] []) (.reg (.gpr 2))) #v[11, 59]
    (.letOp (n := 62) (.exec (π.pc code 356) (fun s => s.RIP = (π.pc code 356)) (mulR64Effect (π.pc code 356) 11) (Reg.operands [.gpr 11, .gpr 0] [])) #v[11, 59]
    (.letOp (n := 63) (.out (π.pc code 357) (shrR64Effect (π.pc code 357) 4 2 11) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 357) (fun s => s.RIP = (π.pc code 357)) (shrR64Effect (π.pc code 357) 4 2 11) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 358) (movR32R32Effect (π.pc code 358) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 358) (fun s => s.RIP = (π.pc code 358)) (movR32R32Effect (π.pc code 358) 2 0 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 359) (imulR64R64Imm32Effect (π.pc code 359) 7 2 2 0x3b9aca00) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 359) (fun s => s.RIP = (π.pc code 359)) (imulR64R64Imm32Effect (π.pc code 359) 7 2 2 0x3b9aca00) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 360) (subR32R32Effect (π.pc code 360) 2 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[6, 67]
    (.letOp (n := 70) (.exec (π.pc code 360) (fun s => s.RIP = (π.pc code 360)) (subR32R32Effect (π.pc code 360) 2 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 67]
    (.terminate (.br ⟨.local 103, RegMap.args [(0, 65), (1, 1), (2, 67), (4, 4), (5, 5), (6, 69), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b106 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 346) (movsxdR64R32Effect (π.pc code 346) 3 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 346) (fun s => s.RIP = (π.pc code 346)) (movsxdR64R32Effect (π.pc code 346) 3 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 347) (movR32M32LowEffect (π.pc code 347) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4, .gpr 1] []) (.reg (.gpr 6))) #v[4, 55]
    (.letOp (n := 58) (.exec (π.pc code 347) (ForAllInputs (DataLoadPre (π.pc code 347) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 347) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 347) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 1] [])) #v[4, 55]
    (.letOp (n := 59) (.out (π.pc code 348) (shlR64Effect (π.pc code 348) 4 6 29) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 348) (fun s => s.RIP = (π.pc code 348)) (shlR64Effect (π.pc code 348) 4 6 29) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 349) (addR64R64Effect (π.pc code 349) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[59, 0]
    (.letOp (n := 62) (.exec (π.pc code 349) (fun s => s.RIP = (π.pc code 349)) (addR64R64Effect (π.pc code 349) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[59, 0]
    (.letOp (n := 63) (.out (π.pc code 350) (xorR32R32Effect (π.pc code 350) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 350) (fun s => s.RIP = (π.pc code 350)) (xorR32R32Effect (π.pc code 350) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 351) (cmpR64Imm32Effect (π.pc code 351) 6 0x3b9aca00) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[61]
    (.letOp (n := 66) (.out (π.pc code 351) (cmpR64Imm32Effect (π.pc code 351) 6 0x3b9aca00) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[61]
    (.letOp (n := 67) (.exec (π.pc code 351) (fun s => s.RIP = (π.pc code 351)) (cmpR64Imm32Effect (π.pc code 351) 6 0x3b9aca00) (Reg.operands [.gpr 6] [])) #v[61]
    (.letOp (n := 68) (.pure (condOp 6)) #v[65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 103, RegMap.args [(0, 63), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 65), (19, 66)] 69⟩ ⟨.local 107, RegMap.args [(0, 63), (1, 55), (4, 4), (5, 5), (6, 61), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 65), (19, 66)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b105 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 344) (subR32Imm8Effect (π.pc code 344) 3 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 344) (fun s => s.RIP = (π.pc code 344)) (subR32Imm8Effect (π.pc code 344) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 345) (andR32Imm32Effect (π.pc code 345) 6 7 0x7ff) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 345) (fun s => s.RIP = (π.pc code 345)) (andR32Imm32Effect (π.pc code 345) 6 7 0x7ff) (Reg.operands [.gpr 7] [])) #v[55]
    (.terminate (.br ⟨.local 106, RegMap.args [(0, 0), (4, 4), (5, 5), (7, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13)] 59⟩)))))

@[cfg_block] noncomputable def b104 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 342) (cmpR32R32Effect (π.pc code 342) 3 7 12) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 12] []) (.flag .ZF)) #v[7, 12]
    (.letOp (n := 56) (.exec (π.pc code 342) (fun s => s.RIP = (π.pc code 342)) (cmpR32R32Effect (π.pc code 342) 3 7 12) (Reg.operands [.gpr 7, .gpr 12] [])) #v[7, 12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 112, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩ ⟨.local 105, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b103 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 337) (movR32R32Effect (π.pc code 337) 3 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 9] []) (.reg (.gpr 2))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 337) (fun s => s.RIP = (π.pc code 337)) (movR32R32Effect (π.pc code 337) 3 2 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.exec (π.pc code 338) (ForAllInputs (DataStorePre (π.pc code 338) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 338) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 338) 6 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 6, .gpr 4, .gpr 1] [])) #v[6, 4, 1]
    (.letOp (n := 58) (.out (π.pc code 339) (andR32Imm32Effect (π.pc code 339) 6 2 0x7ff) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 339) (fun s => s.RIP = (π.pc code 339)) (andR32Imm32Effect (π.pc code 339) 6 2 0x7ff) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 340) (cmpR32R32Effect (π.pc code 340) 2 2 7) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 7] []) (.flag .ZF)) #v[58, 7]
    (.letOp (n := 61) (.exec (π.pc code 340) (fun s => s.RIP = (π.pc code 340)) (cmpR32R32Effect (π.pc code 340) 2 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[58, 7]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 108, RegMap.args [(0, 0), (1, 1), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 60)] 63⟩ ⟨.local 104, RegMap.args [(0, 0), (1, 1), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 60)] 63⟩)))))))))

@[cfg_block] noncomputable def b102 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 334) (movR64Imm64Effect (π.pc code 334) 11 0x44b82fa09b5a53) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 334) (fun s => s.RIP = (π.pc code 334)) (movR64Imm64Effect (π.pc code 334) 11 0x44b82fa09b5a53) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 335) (xorR32R32Effect (π.pc code 335) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 335) (fun s => s.RIP = (π.pc code 335)) (xorR32R32Effect (π.pc code 335) 2 5 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 119, RegMap.args [(4, 4), (5, 57), (10, 10), (11, 55), (12, 12), (13, 13)] 59⟩)))))

@[cfg_block] noncomputable def b101 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 331) (subR32R32Effect (π.pc code 331) 3 10 12) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 12] []) (.reg (.gpr 10))) #v[10, 12]
    (.letOp (n := 56) (.exec (π.pc code 331) (fun s => s.RIP = (π.pc code 331)) (subR32R32Effect (π.pc code 331) 3 10 12) (Reg.operands [.gpr 10, .gpr 12] [])) #v[10, 12]
    (.letOp (n := 57) (.out (π.pc code 332) (movR32R32Effect (π.pc code 332) 3 12 15) (EffectPart.reads (.reg (.gpr 12)) [.gpr 15] []) (.reg (.gpr 12))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 332) (fun s => s.RIP = (π.pc code 332)) (movR32R32Effect (π.pc code 332) 3 12 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 333) (addR32Imm8Effect (π.pc code 333) 4 10 0x9) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 333) (fun s => s.RIP = (π.pc code 333)) (addR32Imm8Effect (π.pc code 333) 4 10 0x9) (Reg.operands [.gpr 10] [])) #v[55]
    (.terminate (.br ⟨.local 102, RegMap.args [(4, 4), (10, 59), (12, 57), (13, 13), (15, 15)] 61⟩)))))))

@[cfg_block] noncomputable def b100 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 328) (movsxdR64R32Effect (π.pc code 328) 3 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 328) (fun s => s.RIP = (π.pc code 328)) (movsxdR64R32Effect (π.pc code 328) 3 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 329) (leaR32Effect (π.pc code 329) 4 13 (.base 6 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 6] []) (.reg (.gpr 13))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 329) (fun s => s.RIP = (π.pc code 329)) (leaR32Effect (π.pc code 329) 4 13 (.base 6 (.d8 0x1))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.exec (π.pc code 330) (ForAllInputs (DataStorePre (π.pc code 330) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 330) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 330) 8 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 8, .gpr 4, .gpr 0] [])) #v[8, 4, 55]
    (.terminate (.br ⟨.local 101, RegMap.args [(0, 55), (4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 57), (15, 15)] 60⟩))))))

@[cfg_block] noncomputable def b99 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 326) (testR32R32Effect (π.pc code 326) 3 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 326) (fun s => s.RIP = (π.pc code 326)) (testR32R32Effect (π.pc code 326) 3 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 101, RegMap.args [(4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 100, RegMap.args [(4, 4), (6, 6), (8, 8), (10, 10), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b98 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 322) (addR32Imm8Effect (π.pc code 322) 4 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 322) (fun s => s.RIP = (π.pc code 322)) (addR32Imm8Effect (π.pc code 322) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 323) (subR32Imm8Effect (π.pc code 323) 4 10 0x9) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 323) (fun s => s.RIP = (π.pc code 323)) (subR32Imm8Effect (π.pc code 323) 4 10 0x9) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.out (π.pc code 324) (andR32Imm32Effect (π.pc code 324) 7 15 0x7ff) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 324) (fun s => s.RIP = (π.pc code 324)) (andR32Imm32Effect (π.pc code 324) 7 15 0x7ff) (Reg.operands [.gpr 15] [])) #v[55]
    (.terminate (.br ⟨.local 94, RegMap.args [(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 59)] 61⟩)))))))

@[cfg_block] noncomputable def b97 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 320) (testR32R32Effect (π.pc code 320) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 320) (fun s => s.RIP = (π.pc code 320)) (testR32R32Effect (π.pc code 320) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 94, RegMap.args [(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 98, RegMap.args [(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b96 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 307) (movR32M32LowEffect (π.pc code 307) 0 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 307) (ForAllInputs (DataLoadPre (π.pc code 307) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 307) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 307) 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 308) (xorR32R32Effect (π.pc code 308) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 308) (fun s => s.RIP = (π.pc code 308)) (xorR32R32Effect (π.pc code 308) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 309) (divR32Effect (π.pc code 309) 3 11) (EffectPart.reads (.reg (.gpr 2)) [.gpr 11, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[11, 57, 55]
    (.letOp (n := 60) (.out (π.pc code 309) (divR32Effect (π.pc code 309) 3 11) (EffectPart.reads (.reg (.gpr 0)) [.gpr 11, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[11, 57, 55]
    (.letOp (n := 61) (.exec (π.pc code 309) (DivPre (fun s => s.RIP = (π.pc code 309)) (fun s => DivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 11 : Operand 32).read s))) (divR32Effect (π.pc code 309) 3 11) (Reg.operands [.gpr 11, .gpr 2, .gpr 0] [])) #v[11, 57, 55]
    (.letOp (n := 62) (.out (π.pc code 310) (leaR32Effect (π.pc code 310) 4 1 (.sib 0 (some 8) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 8] []) (.reg (.gpr 1))) #v[60, 8]
    (.letOp (n := 63) (.exec (π.pc code 310) (fun s => s.RIP = (π.pc code 310)) (leaR32Effect (π.pc code 310) 4 1 (.sib 0 (some 8) 0 .none)) (Reg.operands [.gpr 0, .gpr 8] [])) #v[60, 8]
    (.letOp (n := 64) (.out (π.pc code 311) (movR32R32Effect (π.pc code 311) 3 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[59]
    (.letOp (n := 65) (.exec (π.pc code 311) (fun s => s.RIP = (π.pc code 311)) (movR32R32Effect (π.pc code 311) 3 14 2) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 66) (.out (π.pc code 312) (movR32Imm32Effect (π.pc code 312) 5 0 0x3b9aca00) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 67) (.exec (π.pc code 312) (fun s => s.RIP = (π.pc code 312)) (movR32Imm32Effect (π.pc code 312) 5 0 0x3b9aca00) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.out (π.pc code 313) (xorR32R32Effect (π.pc code 313) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 69) (.exec (π.pc code 313) (fun s => s.RIP = (π.pc code 313)) (xorR32R32Effect (π.pc code 313) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 70) (.out (π.pc code 314) (idivR32Effect (π.pc code 314) 3 11) (EffectPart.reads (.reg (.gpr 0)) [.gpr 11, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[11, 68, 66]
    (.letOp (n := 71) (.exec (π.pc code 314) (DivPre (fun s => s.RIP = (π.pc code 314)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 11 : Operand 32).read s))) (idivR32Effect (π.pc code 314) 3 11) (Reg.operands [.gpr 11, .gpr 2, .gpr 0] [])) #v[11, 68, 66]
    (.letOp (n := 72) (.exec (π.pc code 315) (ForAllInputs (DataStorePre (π.pc code 315) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 315) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 315) 1 (.base 7 .none)) (Reg.operands [.gpr 1, .gpr 7] [])) #v[62, 7]
    (.letOp (n := 73) (.out (π.pc code 316) (imulR32R32Effect (π.pc code 316) 4 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 14] []) (.reg (.gpr 0))) #v[70, 64]
    (.letOp (n := 74) (.exec (π.pc code 316) (fun s => s.RIP = (π.pc code 316)) (imulR32R32Effect (π.pc code 316) 4 0 14) (Reg.operands [.gpr 0, .gpr 14] [])) #v[70, 64]
    (.letOp (n := 75) (.out (π.pc code 317) (movR32R32Effect (π.pc code 317) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 317) (fun s => s.RIP = (π.pc code 317)) (movR32R32Effect (π.pc code 317) 3 8 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.letOp (n := 77) (.out (π.pc code 318) (cmpR32R32Effect (π.pc code 318) 3 9 15) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 15] []) (.flag .ZF)) #v[9, 15]
    (.letOp (n := 78) (.exec (π.pc code 318) (fun s => s.RIP = (π.pc code 318)) (cmpR32R32Effect (π.pc code 318) 3 9 15) (Reg.operands [.gpr 9, .gpr 15] [])) #v[9, 15]
    (.letOp (n := 79) (.pure (condOp 5)) #v[77]
    (.terminate (.condBr (Fin.last 79) ⟨.local 94, RegMap.args [(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 75), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15), (19, 77)] 80⟩ ⟨.local 97, RegMap.args [(0, 73), (1, 62), (4, 4), (6, 6), (7, 7), (8, 75), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 64), (15, 15), (19, 77)] 80⟩))))))))))))))))))))))))))

@[cfg_block] noncomputable def b95 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 305) (cmpR32R32Effect (π.pc code 305) 3 9 13) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 13] []) (.flag .ZF)) #v[9, 13]
    (.letOp (n := 56) (.exec (π.pc code 305) (fun s => s.RIP = (π.pc code 305)) (cmpR32R32Effect (π.pc code 305) 3 9 13) (Reg.operands [.gpr 9, .gpr 13] [])) #v[9, 13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 99, RegMap.args [(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩ ⟨.local 96, RegMap.args [(4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b94 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 303) (addR32Imm8Effect (π.pc code 303) 4 9 0x1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 303) (fun s => s.RIP = (π.pc code 303)) (addR32Imm8Effect (π.pc code 303) 4 9 0x1) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 304) (addR64Imm8Effect (π.pc code 304) 7 0x4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 304) (fun s => s.RIP = (π.pc code 304)) (addR64Imm8Effect (π.pc code 304) 7 0x4) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 95, RegMap.args [(4, 4), (6, 6), (7, 57), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15)] 59⟩)))))

@[cfg_block] noncomputable def b93 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 301) (ForAllInputs (DataStorePre (π.pc code 301) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 301) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 301) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (cutBlock (π.pc code 302))

@[cfg_block] noncomputable def b92 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 300)

@[cfg_block] noncomputable def b91 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 298) (ForAllInputs (DataStorePre (π.pc code 298) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 298) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 298) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (cutBlock (π.pc code 299))

@[cfg_block] noncomputable def b90 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 294) (movR32R32Effect (π.pc code 294) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (movR32R32Effect (π.pc code 294) 2 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 295) (shrR32ClEffect (π.pc code 295) 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 295) (fun s => s.RIP = (π.pc code 295)) (shrR32ClEffect (π.pc code 295) 2 2) (Reg.operands [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 296) (testR32R32Effect (π.pc code 296) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 60) (.exec (π.pc code 296) (fun s => s.RIP = (π.pc code 296)) (testR32R32Effect (π.pc code 296) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[57, 57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 60, RegMap.args [(0, 0), (1, 1), (2, 57), (4, 4), (10, 10), (15, 15), (19, 59)] 62⟩ ⟨.local 91, RegMap.args [(0, 0), (1, 1), (2, 57), (4, 4), (10, 10), (15, 15), (19, 59)] 62⟩))))))))

@[cfg_block] noncomputable def b89 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 287) (leaR32Effect (π.pc code 287) 3 2 (.base 3 (.d8 0xf7))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 287) (fun s => s.RIP = (π.pc code 287)) (leaR32Effect (π.pc code 287) 3 2 (.base 3 (.d8 0xf7))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 288) (movR32M32LowEffect (π.pc code 288) 3 (.sib 4 none 0 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 288) (ForAllInputs (DataLoadPre (π.pc code 288) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 288) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 288) 3 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 289) (leaR32Effect (π.pc code 289) 7 1 (.abs (some 2) 2 0x0)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (leaR32Effect (π.pc code 289) 7 1 (.abs (some 2) 2 0x0)) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 290) (subR32R32Effect (π.pc code 290) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[55, 59]
    (.letOp (n := 62) (.exec (π.pc code 290) (fun s => s.RIP = (π.pc code 290)) (subR32R32Effect (π.pc code 290) 2 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[55, 59]
    (.letOp (n := 63) (.out (π.pc code 291) (leaR32Effect (π.pc code 291) 3 1 (.sib 2 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2, .gpr 3] []) (.reg (.gpr 1))) #v[61, 57]
    (.letOp (n := 64) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (leaR32Effect (π.pc code 291) 3 1 (.sib 2 (some 3) 0 .none)) (Reg.operands [.gpr 2, .gpr 3] [])) #v[61, 57]
    (.letOp (n := 65) (.out (π.pc code 292) (cmpR32Imm8Effect (π.pc code 292) 3 1 0x1e) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[63]
    (.letOp (n := 66) (.out (π.pc code 292) (cmpR32Imm8Effect (π.pc code 292) 3 1 0x1e) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[63]
    (.letOp (n := 67) (.out (π.pc code 292) (cmpR32Imm8Effect (π.pc code 292) 3 1 0x1e) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (cmpR32Imm8Effect (π.pc code 292) 3 1 0x1e) (Reg.operands [.gpr 1] [])) #v[63]
    (.letOp (n := 69) (.pure (condOp 15)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 91, RegMap.args [(0, 0), (1, 63), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15), (19, 65), (20, 66), (21, 67)] 70⟩ ⟨.local 90, RegMap.args [(0, 0), (1, 63), (2, 61), (3, 57), (4, 4), (10, 10), (15, 15), (19, 65), (20, 66), (21, 67)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b88 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 285) (cmpR32Imm8Effect (π.pc code 285) 3 3 0x8) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.out (π.pc code 285) (cmpR32Imm8Effect (π.pc code 285) 3 3 0x8) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 57) (.out (π.pc code 285) (cmpR32Imm8Effect (π.pc code 285) 3 3 0x8) (EffectPart.reads (.flag .OF) [.gpr 3] []) (.flag .OF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 285) (fun s => s.RIP = (π.pc code 285)) (cmpR32Imm8Effect (π.pc code 285) 3 3 0x8) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 93, RegMap.args [(0, 0), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 89, RegMap.args [(0, 0), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b87 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 282) (movR32M32LowEffect (π.pc code 282) 0 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 282) (ForAllInputs (DataLoadPre (π.pc code 282) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 282) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 282) 0 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 283) (cmpR32Imm8Effect (π.pc code 283) 3 3 0x9) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 283) (fun s => s.RIP = (π.pc code 283)) (cmpR32Imm8Effect (π.pc code 283) 3 3 0x9) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 92, RegMap.args [(0, 55), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] 60⟩ ⟨.local 88, RegMap.args [(0, 55), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] 60⟩))))))

@[cfg_block] noncomputable def b86 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 279) (imulR32R32Imm32Effect (π.pc code 279) 6 0 0 0x989680) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (imulR32R32Imm32Effect (π.pc code 279) 6 0 0 0x989680) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 280) (ForAllInputs (DataStorePre (π.pc code 280) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 280) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 280) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩))))

@[cfg_block] noncomputable def b85 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 276) (imulR32R32Imm32Effect (π.pc code 276) 6 0 0 0xf4240) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 276) (fun s => s.RIP = (π.pc code 276)) (imulR32R32Imm32Effect (π.pc code 276) 6 0 0 0xf4240) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 277) (ForAllInputs (DataStorePre (π.pc code 277) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 277) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 277) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩))))

@[cfg_block] noncomputable def b84 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 273) (imulR32R32Imm32Effect (π.pc code 273) 6 0 0 0x186a0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (imulR32R32Imm32Effect (π.pc code 273) 6 0 0 0x186a0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 274) (ForAllInputs (DataStorePre (π.pc code 274) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 274) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 274) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩))))

@[cfg_block] noncomputable def b83 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 270) (imulR32R32Imm32Effect (π.pc code 270) 6 0 0 0x2710) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 270) (fun s => s.RIP = (π.pc code 270)) (imulR32R32Imm32Effect (π.pc code 270) 6 0 0 0x2710) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 271) (ForAllInputs (DataStorePre (π.pc code 271) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 271) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 271) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩))))

@[cfg_block] noncomputable def b82 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 267) (imulR32R32Imm32Effect (π.pc code 267) 6 0 0 0x3e8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (imulR32R32Imm32Effect (π.pc code 267) 6 0 0 0x3e8) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 268) (ForAllInputs (DataStorePre (π.pc code 268) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 268) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 268) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩))))

@[cfg_block] noncomputable def b81 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 264) (imulR32R32Imm8Effect (π.pc code 264) 3 0 0 0x64) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (imulR32R32Imm8Effect (π.pc code 264) 3 0 0 0x64) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 265) (ForAllInputs (DataStorePre (π.pc code 265) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 265) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 265) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩))))

@[cfg_block] noncomputable def b80 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 260) (leaR32Effect (π.pc code 260) 3 0 (.sib 0 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (leaR32Effect (π.pc code 260) 3 0 (.sib 0 (some 0) 2 .none)) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 261) (addR32R32Effect (π.pc code 261) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 261) (fun s => s.RIP = (π.pc code 261)) (addR32R32Effect (π.pc code 261) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.exec (π.pc code 262) (ForAllInputs (DataStorePre (π.pc code 262) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 262) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 262) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[57, 4, 1]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 60⟩))))))

@[cfg_block] noncomputable def b79 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 259)

@[cfg_block] noncomputable def b78 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 258) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 259)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 258) (ForAllInputs (DataPushPre (π.pc code 258))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 259)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 259⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 79, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b77 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 257)

@[cfg_block] noncomputable def b76 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 256) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 257)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 256) (ForAllInputs (DataPushPre (π.pc code 256))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 257)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 257⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 77, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b75 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 248) (addR64Imm32Effect (π.pc code 248) 4 0x2068) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 248) (fun s => s.RIP = (π.pc code 248)) (addR64Imm32Effect (π.pc code 248) 4 0x2068) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 249) (popR64Effect (π.pc code 249) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 249) (popR64Effect (π.pc code 249) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 249) (ForAllInputs (DataPopPre (π.pc code 249))) (popR64Effect (π.pc code 249) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 250) (popR64Effect (π.pc code 250) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 250) (popR64Effect (π.pc code 250) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 250) (ForAllInputs (DataPopPre (π.pc code 250))) (popR64Effect (π.pc code 250) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 251) (popR64Effect (π.pc code 251) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 251) (popR64Effect (π.pc code 251) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 251) (ForAllInputs (DataPopPre (π.pc code 251))) (popR64Effect (π.pc code 251) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 252) (popR64Effect (π.pc code 252) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 252) (popR64Effect (π.pc code 252) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 252) (ForAllInputs (DataPopPre (π.pc code 252))) (popR64Effect (π.pc code 252) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 253) (popR64Effect (π.pc code 253) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 253) (popR64Effect (π.pc code 253) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 253) (ForAllInputs (DataPopPre (π.pc code 253))) (popR64Effect (π.pc code 253) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 254) (popR64Effect (π.pc code 254) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 254) (popR64Effect (π.pc code 254) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 254) (ForAllInputs (DataPopPre (π.pc code 254))) (popR64Effect (π.pc code 254) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 255) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 255) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 255) (ForAllInputs (DataRetPre (π.pc code 255))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b74 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 242) (pxorXmmXmmEffect (π.pc code 242) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 242) (fun s => s.RIP = (π.pc code 242)) (pxorXmmXmmEffect (π.pc code 242) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.out (π.pc code 243) (pxorXmmXmmEffect (π.pc code 243) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 243) (fun s => s.RIP = (π.pc code 243)) (pxorXmmXmmEffect (π.pc code 243) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 59) (.out (π.pc code 244) (cvtsi2sdXmmM32Effect (π.pc code 244) 6 1 (.sib 4 none 0 (.d8 0x54))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.mxcsr))) #v[55, 39, 4]
    (.letOp (n := 60) (.out (π.pc code 244) (cvtsi2sdXmmM32Effect (π.pc code 244) 6 1 (.sib 4 none 0 (.d8 0x54))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 4] []) (.reg (.xmm 1))) #v[55, 39, 4]
    (.letOp (n := 61) (.exec (π.pc code 244) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 244) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 244) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (π.pc code 244) 6 1 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.xmm 1, .mxcsr, .gpr 4] [])) #v[55, 39, 4]
    (.letOp (n := 62) (.out (π.pc code 245) (mulsdXmmXmmEffect (π.pc code 245) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[60, 57, 59]
    (.letOp (n := 63) (.out (π.pc code 245) (mulsdXmmXmmEffect (π.pc code 245) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[60, 57, 59]
    (.letOp (n := 64) (.exec (π.pc code 245) (FpMasked (fun s => s.RIP = (π.pc code 245))) (mulsdXmmXmmEffect (π.pc code 245) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[60, 57, 59]
    (.letOp (n := 65) (.exec (π.pc code 246) (ForAllInputs (DataStorePre (π.pc code 246) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 246) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 246) 5 1 (.sib 4 none 0 .none)) (Reg.operands [.xmm 1, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 66) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 0)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 0))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 67) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 1)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 1))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 68) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 2)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 2))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 69) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 3)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 3))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 70) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 4)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 4))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 71) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 5)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 5))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 72) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 6)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 6))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 73) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 7)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 7))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 74) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.ftw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.ftw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 75) (.out (π.pc code 247) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fsw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fsw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 76) (.exec (π.pc code 247) (X87Guard false (ForAllInputs (DataLoadPre (π.pc code 247) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 247) + BitVec.ofNat 64 3)) 8))) (fld64Effect (π.pc code 247) 3 (.sib 4 none 0 .none)) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.terminate (.br ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 66), (41, 67), (42, 68), (43, 69), (44, 70), (45, 71), (46, 72), (47, 73), (48, 75), (50, 74), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b73 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 241)

@[cfg_block] noncomputable def b72 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 238) (xorR32R32Effect (π.pc code 238) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 238) (fun s => s.RIP = (π.pc code 238)) (xorR32R32Effect (π.pc code 238) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 239) (movR64R64Effect (π.pc code 239) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (movR64R64Effect (π.pc code 239) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 240) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 241)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 240) (ForAllInputs (DataPushPre (π.pc code 240))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 241)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 241⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 73, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 237) (ForAllInputs (DataStorePre (π.pc code 237) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 237) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 237) 6 (.base 0 .none) 0x16) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 72, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 236) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 237)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 236) (ForAllInputs (DataPushPre (π.pc code 236))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 237)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 237⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 71, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 234) (testR32R32Effect (π.pc code 234) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (testR32R32Effect (π.pc code 234) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 209, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b68 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 72, RegMap.args (entryMap (live 68)) 55⟩)

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 230) (movR32M32Effect (π.pc code 230) 10 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 230) (ForAllInputs (DataLoadPre (π.pc code 230) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 230) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 230) 10 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 231) (testR32R32Effect (π.pc code 231) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 231) (fun s => s.RIP = (π.pc code 231)) (testR32R32Effect (π.pc code 231) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 68, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 228) (addR64R64Effect (π.pc code 228) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0] []) (.reg (.gpr 3))) #v[3, 0]
    (.letOp (n := 56) (.exec (π.pc code 228) (fun s => s.RIP = (π.pc code 228)) (addR64R64Effect (π.pc code 228) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.terminate (.br ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 224) (movR32M32Effect (π.pc code 224) 8 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 224) (ForAllInputs (DataLoadPre (π.pc code 224) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 224) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 224) 8 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 225) (movR64Imm64Effect (π.pc code 225) 1 0x8000000000000000) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 225) (fun s => s.RIP = (π.pc code 225)) (movR64Imm64Effect (π.pc code 225) 1 0x8000000000000000) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 226) (cmpR64R64Effect (π.pc code 226) 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[0, 57]
    (.letOp (n := 60) (.exec (π.pc code 226) (fun s => s.RIP = (π.pc code 226)) (cmpR64R64Effect (π.pc code 226) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 67, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 66, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 220) (movR32M32LowEffect (π.pc code 220) 6 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 220) (ForAllInputs (DataLoadPre (π.pc code 220) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 220) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 220) 6 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 221) (movR64R64Effect (π.pc code 221) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (movR64R64Effect (π.pc code 221) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.exec (π.pc code 222) (ForAllInputs (DataStorePre (π.pc code 222) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 222) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 222) 8 (.sib 4 none 0 .none)) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 60) (.out (π.pc code 223) (callEffect (fun _ => (π.sym "scanexp")) (π.pc code 224)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 223) (ForAllInputs (DataPushPre (π.pc code 223))) (callEffect (fun _ => (π.sym "scanexp")) (π.pc code 224)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 224⟩) #v[]
    (.terminate (.call ⟨.fn "scanexp", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 65, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 208) (testR32R32Effect (π.pc code 208) 3 10 10) (EffectPart.reads (.flag .SF) [.gpr 10, .gpr 10] []) (.flag .SF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (testR32R32Effect (π.pc code 208) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.letOp (n := 57) (.out (π.pc code 209) (leaR32Effect (π.pc code 209) 5 0 (.sib 12 none 0 (.d8 0x9))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (leaR32Effect (π.pc code 209) 5 0 (.sib 12 none 0 (.d8 0x9))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 210) (leaR64Effect (π.pc code 210) 2 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (leaR64Effect (π.pc code 210) 2 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 211) (atFlags (condHolds 8) (cmovR32R32Effect (π.pc code 211) 4 12 0)) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF]) (.reg (.gpr 12))) #v[12, 57, 55]
    (.letOp (n := 62) (.exec (π.pc code 211) (fun s => s.RIP = (π.pc code 211)) (atFlags (condHolds 8) (cmovR32R32Effect (π.pc code 211) 4 12 0)) (Reg.operands [.gpr 12, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF])) #v[12, 57, 55]
    (.letOp (n := 63) (.out (π.pc code 212) (movR32Imm32Effect (π.pc code 212) 5 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (movR32Imm32Effect (π.pc code 212) 5 0 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 213) (xorR32R32Effect (π.pc code 213) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 213) (fun s => s.RIP = (π.pc code 213)) (xorR32R32Effect (π.pc code 213) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 214) (xorR32R32Effect (π.pc code 214) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (xorR32R32Effect (π.pc code 214) 3 15 15) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 215) (xorR32R32Effect (π.pc code 215) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 215) (fun s => s.RIP = (π.pc code 215)) (xorR32R32Effect (π.pc code 215) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 216) (subR32R32Effect (π.pc code 216) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 12] []) (.reg (.gpr 0))) #v[63, 61]
    (.letOp (n := 72) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (subR32R32Effect (π.pc code 216) 3 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[63, 61]
    (.letOp (n := 73) (.out (π.pc code 217) (cdqeEffect (π.pc code 217) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (cdqeEffect (π.pc code 217) 2) (Reg.operands [.gpr 0] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 218) (movR32M32Effect (π.pc code 218) 11 (.sib 2 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 11)) [.gpr 2, .gpr 0] []) (.reg (.gpr 11))) #v[59, 73]
    (.letOp (n := 76) (.exec (π.pc code 218) (ForAllInputs (DataLoadPre (π.pc code 218) (fun s => AddrMode.addr (.sib 2 (some 0) 2 .none) s ((π.pc code 218) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 218) 11 (.sib 2 (some 0) 2 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[59, 73]
    (.terminate (.br ⟨.local 95, RegMap.args [(0, 73), (2, 59), (4, 4), (6, 6), (7, 7), (8, 65), (9, 69), (10, 10), (11, 75), (12, 61), (13, 13), (15, 67)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 197) (movsxdR64R32Effect (π.pc code 197) 3 12 10) (EffectPart.reads (.reg (.gpr 12)) [.gpr 10] []) (.reg (.gpr 12))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (movsxdR64R32Effect (π.pc code 197) 3 12 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 198) (movR32R32Effect (π.pc code 198) 3 0 10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 10] []) (.reg (.gpr 0))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (movR32R32Effect (π.pc code 198) 3 0 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.out (π.pc code 199) (movR32R32Effect (π.pc code 199) 3 13 6) (EffectPart.reads (.reg (.gpr 13)) [.gpr 6] []) (.reg (.gpr 13))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (movR32R32Effect (π.pc code 199) 3 13 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 200) (imulR64R64Imm32Effect (π.pc code 200) 7 12 12 0x38e38e39) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (imulR64R64Imm32Effect (π.pc code 200) 7 12 12 0x38e38e39) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 201) (sarR32Effect (π.pc code 201) 3 0 31) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (sarR32Effect (π.pc code 201) 3 0 31) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 65) (.out (π.pc code 202) (sarR64Effect (π.pc code 202) 4 12 33) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (sarR64Effect (π.pc code 202) 4 12 33) (Reg.operands [.gpr 12, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 203) (subR32R32Effect (π.pc code 203) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0] []) (.reg (.gpr 12))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (subR32R32Effect (π.pc code 203) 3 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[65, 63]
    (.letOp (n := 69) (.out (π.pc code 204) (leaR32Effect (π.pc code 204) 4 0 (.sib 12 (some 12) 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12, .gpr 12] []) (.reg (.gpr 0))) #v[67, 67]
    (.letOp (n := 70) (.exec (π.pc code 204) (fun s => s.RIP = (π.pc code 204)) (leaR32Effect (π.pc code 204) 4 0 (.sib 12 (some 12) 3 .none)) (Reg.operands [.gpr 12, .gpr 12] [])) #v[67, 67]
    (.letOp (n := 71) (.out (π.pc code 205) (movR32R32Effect (π.pc code 205) 3 12 10) (EffectPart.reads (.reg (.gpr 12)) [.gpr 10] []) (.reg (.gpr 12))) #v[10]
    (.letOp (n := 72) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (movR32R32Effect (π.pc code 205) 3 12 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 73) (.out (π.pc code 206) (subR32R32Effect (π.pc code 206) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0] []) (.reg (.gpr 12))) #v[71, 69]
    (.letOp (n := 74) (.out (π.pc code 206) (subR32R32Effect (π.pc code 206) 3 12 0) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 0] []) (.flag .ZF)) #v[71, 69]
    (.letOp (n := 75) (.exec (π.pc code 206) (fun s => s.RIP = (π.pc code 206)) (subR32R32Effect (π.pc code 206) 3 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[71, 69]
    (.letOp (n := 76) (.pure (condOp 4)) #v[74]
    (.terminate (.condBr (Fin.last 76) ⟨.local 102, RegMap.args [(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 73), (13, 59), (19, 74)] 77⟩ ⟨.local 63, RegMap.args [(0, 69), (4, 4), (6, 6), (7, 7), (10, 10), (12, 73), (13, 59), (19, 74)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 192) (movR64R64Effect (π.pc code 192) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (movR64R64Effect (π.pc code 192) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 193) (leaR64Effect (π.pc code 193) 15 (.base 15 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (leaR64Effect (π.pc code 193) 15 (.base 15 (.d8 0xff))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 194) (movR32M32Effect (π.pc code 194) 9 (.sib 7 (some 6) 2 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7, .gpr 6] []) (.reg (.gpr 9))) #v[7, 55]
    (.letOp (n := 60) (.exec (π.pc code 194) (ForAllInputs (DataLoadPre (π.pc code 194) (fun s => AddrMode.addr (.sib 7 (some 6) 2 (.d8 0xfc)) s ((π.pc code 194) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 194) 9 (.sib 7 (some 6) 2 (.d8 0xfc))) (Reg.operands [.gpr 7, .gpr 6] [])) #v[7, 55]
    (.letOp (n := 61) (.out (π.pc code 195) (testR32R32Effect (π.pc code 195) 3 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 62) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (testR32R32Effect (π.pc code 195) 3 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[59, 59]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 61, RegMap.args [(4, 4), (6, 55), (7, 7), (9, 59), (10, 10), (15, 57), (19, 61)] 64⟩ ⟨.local 62, RegMap.args [(4, 4), (6, 55), (7, 7), (9, 59), (10, 10), (15, 57), (19, 61)] 64⟩))))))))))

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 189) (movsxdR64R32Effect (π.pc code 189) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (movsxdR64R32Effect (π.pc code 189) 3 15 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 190) (leaR64Effect (π.pc code 190) 7 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (leaR64Effect (π.pc code 190) 7 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (fun _ => nopEffect (π.pc code 191) 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 61, RegMap.args [(4, 4), (7, 57), (10, 10), (15, 55)] 60⟩))))))

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 187) (cmpR32Imm8Effect (π.pc code 187) 3 3 0x11) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.out (π.pc code 187) (cmpR32Imm8Effect (π.pc code 187) 3 3 0x11) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 57) (.out (π.pc code 187) (cmpR32Imm8Effect (π.pc code 187) 3 3 0x11) (EffectPart.reads (.flag .OF) [.gpr 3] []) (.flag .OF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (cmpR32Imm8Effect (π.pc code 187) 3 3 0x11) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 87, RegMap.args [(3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 60, RegMap.args [(3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 181) (movR32Imm32Effect (π.pc code 181) 5 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (movR32Imm32Effect (π.pc code 181) 5 0 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 182) (movR32R32Effect (π.pc code 182) 3 10 3) (EffectPart.reads (.reg (.gpr 10)) [.gpr 3] []) (.reg (.gpr 10))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (movR32R32Effect (π.pc code 182) 3 10 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 183) (cmpR32R32Effect (π.pc code 183) 2 3 0) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 0] []) (.flag .ZF)) #v[3, 55]
    (.letOp (n := 60) (.out (π.pc code 183) (cmpR32R32Effect (π.pc code 183) 2 3 0) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 0] []) (.flag .SF)) #v[3, 55]
    (.letOp (n := 61) (.out (π.pc code 183) (cmpR32R32Effect (π.pc code 183) 2 3 0) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 0] []) (.flag .OF)) #v[3, 55]
    (.letOp (n := 62) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (cmpR32R32Effect (π.pc code 183) 2 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 55]
    (.letOp (n := 63) (.out (π.pc code 184) (atFlags (condHolds 14) (cmovR32R32Effect (π.pc code 184) 3 0 3)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 0))) #v[55, 3, 59, 60, 61]
    (.letOp (n := 64) (.exec (π.pc code 184) (fun s => s.RIP = (π.pc code 184)) (atFlags (condHolds 14) (cmovR32R32Effect (π.pc code 184) 3 0 3)) (Reg.operands [.gpr 0, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[55, 3, 59, 60, 61]
    (.letOp (n := 65) (.out (π.pc code 185) (cmpR32R32Effect (π.pc code 185) 3 8 0) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 0] []) (.flag .ZF)) #v[8, 63]
    (.letOp (n := 66) (.out (π.pc code 185) (cmpR32R32Effect (π.pc code 185) 3 8 0) (EffectPart.reads (.flag .SF) [.gpr 8, .gpr 0] []) (.flag .SF)) #v[8, 63]
    (.letOp (n := 67) (.out (π.pc code 185) (cmpR32R32Effect (π.pc code 185) 3 8 0) (EffectPart.reads (.flag .OF) [.gpr 8, .gpr 0] []) (.flag .OF)) #v[8, 63]
    (.letOp (n := 68) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (cmpR32R32Effect (π.pc code 185) 3 8 0) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 63]
    (.letOp (n := 69) (.pure (condOp 15)) #v[65, 66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 60, RegMap.args [(0, 63), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 65), (20, 66), (21, 67)] 70⟩ ⟨.local 59, RegMap.args [(0, 63), (3, 3), (4, 4), (8, 8), (10, 57), (15, 15), (19, 65), (20, 66), (21, 67)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 180) (addR32Imm8Effect (π.pc code 180) 4 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (addR32Imm8Effect (π.pc code 180) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.terminate (.br ⟨.local 58, RegMap.args [(3, 3), (4, 4), (8, 8), (15, 55)] 57⟩)))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 178) (imulR32R32Imm32Effect (π.pc code 178) 6 0 0 0x5f5e100) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (imulR32R32Imm32Effect (π.pc code 178) 6 0 0 0x5f5e100) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 179) (ForAllInputs (DataStorePre (π.pc code 179) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 179) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 179) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 4, .gpr 1] [])) #v[55, 4, 1]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (15, 15)] 58⟩))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 176) (cmpR32Imm8Effect (π.pc code 176) 3 6 0x7) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (cmpR32Imm8Effect (π.pc code 176) 3 6 0x7) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 86, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 56, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (6, 6), (8, 8), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 173) (leaR32Effect (π.pc code 173) 3 6 (.base 5 (.d8 0x6))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 173) (fun s => s.RIP = (π.pc code 173)) (leaR32Effect (π.pc code 173) 3 6 (.base 5 (.d8 0x6))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 174) (cmpR32Imm8Effect (π.pc code 174) 3 5 0x3) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (cmpR32Imm8Effect (π.pc code 174) 3 5 0x3) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 85, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (15, 15), (19, 57)] 60⟩ ⟨.local 55, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (15, 15), (19, 57)] 60⟩))))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 171) (cmpR32Imm8Effect (π.pc code 171) 3 5 0x4) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (cmpR32Imm8Effect (π.pc code 171) 3 5 0x4) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 84, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 54, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 169) (cmpR32Imm8Effect (π.pc code 169) 3 5 0x5) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (cmpR32Imm8Effect (π.pc code 169) 3 5 0x5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 83, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 53, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 167) (cmpR32Imm8Effect (π.pc code 167) 3 5 0x6) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (cmpR32Imm8Effect (π.pc code 167) 3 5 0x6) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 82, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 52, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 165) (cmpR32Imm8Effect (π.pc code 165) 3 5 0x7) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (cmpR32Imm8Effect (π.pc code 165) 3 5 0x7) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 81, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 51, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 162) (movsxdR64R32Effect (π.pc code 162) 3 1 15) (EffectPart.reads (.reg (.gpr 1)) [.gpr 15] []) (.reg (.gpr 1))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 162) (fun s => s.RIP = (π.pc code 162)) (movsxdR64R32Effect (π.pc code 162) 3 1 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 163) (movR32M32LowEffect (π.pc code 163) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 1] []) (.reg (.gpr 0))) #v[4, 55]
    (.letOp (n := 58) (.exec (π.pc code 163) (ForAllInputs (DataLoadPre (π.pc code 163) (fun s => AddrMode.addr (.sib 4 (some 1) 2 (.d8 0x60)) s ((π.pc code 163) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 163) 0 (.sib 4 (some 1) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 1] [])) #v[4, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[19]
    (.terminate (.condBr (Fin.last 59) ⟨.local 80, RegMap.args [(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 19)] 60⟩ ⟨.local 50, RegMap.args [(0, 57), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 19)] 60⟩))))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 160) (cmpR32Imm8Effect (π.pc code 160) 3 5 0x8) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.out (π.pc code 160) (cmpR32Imm8Effect (π.pc code 160) 3 5 0x8) (EffectPart.reads (.flag .SF) [.gpr 5] []) (.flag .SF)) #v[5]
    (.letOp (n := 57) (.out (π.pc code 160) (cmpR32Imm8Effect (π.pc code 160) 3 5 0x8) (EffectPart.reads (.flag .OF) [.gpr 5] []) (.flag .OF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (cmpR32Imm8Effect (π.pc code 160) 3 5 0x8) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 57, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 49, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 158) (testR32R32Effect (π.pc code 158) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (testR32R32Effect (π.pc code 158) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 58, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩ ⟨.local 48, RegMap.args [(3, 3), (4, 4), (5, 5), (8, 8), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 153) (movR32R32Effect (π.pc code 153) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (movR32R32Effect (π.pc code 153) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 154) (addR32Imm8Effect (π.pc code 154) 3 0 0x80) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (addR32Imm8Effect (π.pc code 154) 3 0 0x80) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 155) (cdqeEffect (π.pc code 155) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (cdqeEffect (π.pc code 155) 2) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 156) (cmpR64R64Effect (π.pc code 156) 0 3) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[59, 3]
    (.letOp (n := 62) (.out (π.pc code 156) (cmpR64R64Effect (π.pc code 156) 0 3) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 3] []) (.flag .SF)) #v[59, 3]
    (.letOp (n := 63) (.out (π.pc code 156) (cmpR64R64Effect (π.pc code 156) 0 3) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 3] []) (.flag .OF)) #v[59, 3]
    (.letOp (n := 64) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (cmpR64R64Effect (π.pc code 156) 0 3) (Reg.operands [.gpr 0, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 65) (.pure (condOp 15)) #v[61, 62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 78, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 47, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 144) (movR32M32LowEffect (π.pc code 144) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 144) (ForAllInputs (DataLoadPre (π.pc code 144) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 144) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 144) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 145) (movR32R32Effect (π.pc code 145) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (movR32R32Effect (π.pc code 145) 2 0 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 146) (shrR32Effect (π.pc code 146) 3 0 31) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (shrR32Effect (π.pc code 146) 3 0 31) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 147) (addR32R32Effect (π.pc code 147) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[59, 55]
    (.letOp (n := 62) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (addR32R32Effect (π.pc code 147) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[59, 55]
    (.letOp (n := 63) (.out (π.pc code 148) (sarR32Effect (π.pc code 148) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (sarR32Effect (π.pc code 148) 2 0 1) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 149) (negR32Effect (π.pc code 149) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (negR32Effect (π.pc code 149) 2 0) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 150) (cdqeEffect (π.pc code 150) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (cdqeEffect (π.pc code 150) 2) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 151) (cmpR64R64Effect (π.pc code 151) 0 3) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 3] []) (.flag .SF)) #v[67, 3]
    (.letOp (n := 70) (.out (π.pc code 151) (cmpR64R64Effect (π.pc code 151) 0 3) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 3] []) (.flag .OF)) #v[67, 3]
    (.letOp (n := 71) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (cmpR64R64Effect (π.pc code 151) 0 3) (Reg.operands [.gpr 0, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 72) (.pure (condOp 12)) #v[69, 70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 76, RegMap.args [(0, 67), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 69), (21, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 46, RegMap.args [(0, 67), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 69), (21, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 139) (movR32R32Effect (π.pc code 139) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (movR32R32Effect (π.pc code 139) 2 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 140) (movR32R32Effect (π.pc code 140) 2 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (movR32R32Effect (π.pc code 140) 2 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 141) (shrR32ClEffect (π.pc code 141) 2 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (shrR32ClEffect (π.pc code 141) 2 6) (Reg.operands [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 57]
    (.letOp (n := 61) (.out (π.pc code 142) (testR32R32Effect (π.pc code 142) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 62) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (testR32R32Effect (π.pc code 142) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[59, 59]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 92, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 45, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 136) (movR32M32LowEffect (π.pc code 136) 7 (.sib 4 none 0 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 136) (ForAllInputs (DataLoadPre (π.pc code 136) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 136) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 136) 7 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 137) (cmpR32Imm8Effect (π.pc code 137) 3 7 0x1e) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 137) (cmpR32Imm8Effect (π.pc code 137) 3 7 0x1e) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[55]
    (.letOp (n := 59) (.out (π.pc code 137) (cmpR32Imm8Effect (π.pc code 137) 3 7 0x1e) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (cmpR32Imm8Effect (π.pc code 137) 3 7 0x1e) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 92, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 44, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 134) (cmpR64Imm8Effect (π.pc code 134) 14 0x9) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[14]
    (.letOp (n := 56) (.out (π.pc code 134) (cmpR64Imm8Effect (π.pc code 134) 14 0x9) (EffectPart.reads (.flag .SF) [.gpr 14] []) (.flag .SF)) #v[14]
    (.letOp (n := 57) (.out (π.pc code 134) (cmpR64Imm8Effect (π.pc code 134) 14 0x9) (EffectPart.reads (.flag .OF) [.gpr 14] []) (.flag .OF)) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (cmpR64Imm8Effect (π.pc code 134) 14 0x9) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 45, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 43, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 132) (cmpR64R64Effect (π.pc code 132) 14 3) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 3] []) (.flag .ZF)) #v[14, 3]
    (.letOp (n := 56) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (cmpR64R64Effect (π.pc code 132) 14 3) (Reg.operands [.gpr 14, .gpr 3] [])) #v[14, 3]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 45, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 42, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 129) (movR32M32LowEffect (π.pc code 129) 0 (.sib 4 none 0 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 129) (ForAllInputs (DataLoadPre (π.pc code 129) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 129) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 129) 0 (.sib 4 none 0 (.d8 0x60))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 130) (testR32R32Effect (π.pc code 130) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (testR32R32Effect (π.pc code 130) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 74, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 41, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 128) (ForAllInputs (DataRmwPre (π.pc code 128) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 128) + BitVec.ofNat 64 6)) 8)) (subMImm8Effect (π.pc code 128) 6 64 (.sib 12 none 0 (.d8 0x8)) 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 40, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 126) (cmpMImm8Effect (π.pc code 126) 9 64 (.sib 12 none 0 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 12] []) (.flag .SF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 126) (ForAllInputs (DataLoadPre (π.pc code 126) (fun s => AddrMode.addr (.sib 12 none 0 (.d32 0xc0)) s ((π.pc code 126) + BitVec.ofNat 64 9)) 8)) (cmpMImm8Effect (π.pc code 126) 9 64 (.sib 12 none 0 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 40, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 39, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 124) (testR32R32Effect (π.pc code 124) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (testR32R32Effect (π.pc code 124) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 120) (movR32R32Effect (π.pc code 120) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (movR32R32Effect (π.pc code 120) 2 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 121) (orR32Imm8Effect (π.pc code 121) 3 1 0x20) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (orR32Imm8Effect (π.pc code 121) 3 1 0x20) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 122) (cmpR32Imm8Effect (π.pc code 122) 3 1 0x65) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (cmpR32Imm8Effect (π.pc code 122) 3 1 0x65) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 64, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 37, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (testR32R32Effect (π.pc code 116) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 56) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (testR32R32Effect (π.pc code 116) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 57) (.out (π.pc code 117) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 117) 4 3 14)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 3))) #v[3, 14, 55]
    (.letOp (n := 58) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 117) 4 3 14)) (Reg.operands [.gpr 3, .gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[3, 14, 55]
    (.letOp (n := 59) (.out (π.pc code 118) (testR32R32Effect (π.pc code 118) 3 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 60) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (testR32R32Effect (π.pc code 118) 3 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 69, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 36, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 113) (movR32M32LowEffect (π.pc code 113) 6 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 113) (ForAllInputs (DataLoadPre (π.pc code 113) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 113) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 113) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 114) (movR32M32Effect (π.pc code 114) 8 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 114) (ForAllInputs (DataLoadPre (π.pc code 114) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 114) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 114) 8 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 109) (movR64R64Effect (π.pc code 109) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (movR64R64Effect (π.pc code 109) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 110) (ForAllInputs (DataStorePre (π.pc code 110) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 110) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 110) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 58) (.exec (π.pc code 111) (ForAllInputs (DataStorePre (π.pc code 111) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 111) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 111) 8 (.sib 4 none 0 .none)) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 59) (.out (π.pc code 112) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 113)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 112) (ForAllInputs (DataPushPre (π.pc code 112))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 113)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 113⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 34, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (movR64R64Effect (π.pc code 106) 3 14) (EffectPart.reads (.reg (.gpr 3)) [.gpr 14] []) (.reg (.gpr 3))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (movR64R64Effect (π.pc code 106) 3 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 107) (movR32Imm32Effect (π.pc code 107) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (movR32Imm32Effect (π.pc code 107) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 27, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 104) (testR32R32Effect (π.pc code 104) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 56) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (testR32R32Effect (π.pc code 104) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 208, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (cmpR32Imm8Effect (π.pc code 102) 3 0 0x2e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (cmpR32Imm8Effect (π.pc code 102) 3 0 0x2e) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 99) (leaR32Effect (π.pc code 99) 3 7 (.base 0 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (leaR32Effect (π.pc code 99) 3 7 (.base 0 (.d8 0xd0))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 100) (cmpR32Imm8Effect (π.pc code 100) 3 7 0x9) (EffectPart.reads (.flag .CF) [.gpr 7] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 100) (cmpR32Imm8Effect (π.pc code 100) 3 7 0x9) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (cmpR32Imm8Effect (π.pc code 100) 3 7 0x9) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (leaR64Effect (π.pc code 96) 7 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (leaR64Effect (π.pc code 96) 7 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 97) (ForAllInputs (DataStorePre (π.pc code 97) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 97) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 97) 7 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 7, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 58) (.out (π.pc code 98) (movzxR32M8Effect (π.pc code 98) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 98) (ForAllInputs (DataLoadPre (π.pc code 98) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 98) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 98) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (movR64M64Effect (π.pc code 93) 0 (.sib 12 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 93) (ForAllInputs (DataLoadPre (π.pc code 93) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 93) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 93) 0 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 94) (cmpR64M64Effect (π.pc code 94) 0 (.sib 12 none 0 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 12] []) (.flag .ZF)) #v[55, 12]
    (.letOp (n := 58) (.exec (π.pc code 94) (ForAllInputs (DataLoadPre (π.pc code 94) (fun s => AddrMode.addr (.sib 12 none 0 (.d32 0xb8)) s ((π.pc code 94) + BitVec.ofNat 64 8)) 8)) (cmpR64M64Effect (π.pc code 94) 0 (.sib 12 none 0 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 33, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 28, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 91) (ForAllInputs (DataRmwPre (π.pc code 91) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x2050)) s ((π.pc code 91) + BitVec.ofNat 64 8)) 4)) (orMImm8Effect (π.pc code 91) 8 32 (.sib 4 none 0 (.d32 0x2050)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 92) (movR32Imm32Effect (π.pc code 92) 6 8 0x47dc) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (movR32Imm32Effect (π.pc code 92) 6 8 0x47dc) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 27, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (cmpR32Imm8Effect (π.pc code 89) 3 0 0x30) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (cmpR32Imm8Effect (π.pc code 89) 3 0 0x30) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 85) (ForAllInputs (DataStorePre (π.pc code 85) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 85) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 85) 7 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 7, .gpr 4, .gpr 0] [])) #v[7, 4, 0]
    (.letOp (n := 56) (.out (π.pc code 86) (movR32Imm32Effect (π.pc code 86) 6 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (movR32Imm32Effect (π.pc code 86) 6 13 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 87) (movR32Imm32Effect (π.pc code 87) 5 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (movR32Imm32Effect (π.pc code 87) 5 5 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 58), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 56), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (addR32Imm8Effect (π.pc code 81) 4 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (addR32Imm8Effect (π.pc code 81) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 82) (movR32Imm32Effect (π.pc code 82) 6 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (movR32Imm32Effect (π.pc code 82) 6 13 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 83) (xorR32R32Effect (π.pc code 83) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (xorR32R32Effect (π.pc code 83) 2 5 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 27, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 73) (movR32M32LowEffect (π.pc code 73) 1 (.sib 4 (some 0) 2 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4, .gpr 0] []) (.reg (.gpr 1))) #v[4, 0]
    (.letOp (n := 56) (.exec (π.pc code 73) (ForAllInputs (DataLoadPre (π.pc code 73) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 73) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 73) 1 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 0]
    (.letOp (n := 57) (.out (π.pc code 74) (addR32Imm8Effect (π.pc code 74) 3 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (addR32Imm8Effect (π.pc code 74) 3 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 75) (movR32Imm32Effect (π.pc code 75) 6 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (movR32Imm32Effect (π.pc code 75) 6 13 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 76) (leaR32Effect (π.pc code 76) 3 1 (.sib 1 (some 1) 2 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 1] []) (.reg (.gpr 1))) #v[55, 55]
    (.letOp (n := 62) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (leaR32Effect (π.pc code 76) 3 1 (.sib 1 (some 1) 2 .none)) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 63) (.out (π.pc code 77) (leaR32Effect (π.pc code 77) 3 1 (.sib 7 (some 1) 1 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7, .gpr 1] []) (.reg (.gpr 1))) #v[7, 61]
    (.letOp (n := 64) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (leaR32Effect (π.pc code 77) 3 1 (.sib 7 (some 1) 1 .none)) (Reg.operands [.gpr 7, .gpr 1] [])) #v[7, 61]
    (.letOp (n := 65) (.exec (π.pc code 78) (ForAllInputs (DataStorePre (π.pc code 78) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x60)) s ((π.pc code 78) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 78) 1 (.sib 4 (some 0) 2 (.d8 0x60))) (Reg.operands [.gpr 1, .gpr 4, .gpr 0] [])) #v[63, 4, 0]
    (.letOp (n := 66) (.out (π.pc code 79) (cmpR32Imm8Effect (π.pc code 79) 3 5 0x9) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[57]
    (.letOp (n := 67) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (cmpR32Imm8Effect (π.pc code 79) 3 5 0x9) (Reg.operands [.gpr 5] [])) #v[57]
    (.letOp (n := 68) (.pure (condOp 5)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 27, RegMap.args [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (cmpR32Imm8Effect (π.pc code 68) 3 0 0x30) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (cmpR32Imm8Effect (π.pc code 68) 3 0 0x30) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 69) (movsxdR64R32Effect (π.pc code 69) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (movsxdR64R32Effect (π.pc code 69) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 70) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 70) 4 8 14)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 8))) #v[8, 14, 55]
    (.letOp (n := 60) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 70) 4 8 14)) (Reg.operands [.gpr 8, .gpr 14, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[8, 14, 55]
    (.letOp (n := 61) (.out (π.pc code 71) (testR32R32Effect (π.pc code 71) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 62) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (testR32R32Effect (π.pc code 71) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 24, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 22, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (addR64Imm8Effect (π.pc code 65) 14 0x1) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (addR64Imm8Effect (π.pc code 65) 14 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 66) (cmpR32Imm32Effect (π.pc code 66) 7 15 0x7fc) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 58) (.out (π.pc code 66) (cmpR32Imm32Effect (π.pc code 66) 7 15 0x7fc) (EffectPart.reads (.flag .SF) [.gpr 15] []) (.flag .SF)) #v[15]
    (.letOp (n := 59) (.out (π.pc code 66) (cmpR32Imm32Effect (π.pc code 66) 7 15 0x7fc) (EffectPart.reads (.flag .OF) [.gpr 15] []) (.flag .OF)) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (cmpR32Imm32Effect (π.pc code 66) 7 15 0x7fc) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 63) (cmpR32Imm8Effect (π.pc code 63) 3 0 0x2e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (cmpR32Imm8Effect (π.pc code 63) 3 0 0x2e) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (movR32Imm32Effect (π.pc code 61) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (movR32Imm32Effect (π.pc code 61) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (leaR64Effect (π.pc code 57) 1 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (leaR64Effect (π.pc code 57) 1 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 58) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 58) 1 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 58) (.out (π.pc code 59) (movzxR32M8Effect (π.pc code 59) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 59) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 59) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 58), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movR64M64Effect (π.pc code 53) 0 (.sib 12 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 53) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 53) 0 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 54) (subR64Imm8Effect (π.pc code 54) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (subR64Imm8Effect (π.pc code 54) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 55) (cmpR64M64Effect (π.pc code 55) 0 (.sib 12 none 0 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 12] []) (.flag .ZF)) #v[55, 12]
    (.letOp (n := 60) (.exec (π.pc code 55) (ForAllInputs (DataLoadPre (π.pc code 55) (fun s => AddrMode.addr (.sib 12 none 0 (.d32 0xb8)) s ((π.pc code 55) + BitVec.ofNat 64 8)) 8)) (cmpR64M64Effect (π.pc code 55) 0 (.sib 12 none 0 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 13, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 17, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (cmpR32Imm8Effect (π.pc code 51) 3 0 0x30) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (cmpR32Imm8Effect (π.pc code 51) 3 0 0x30) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (movR32Imm32Effect (π.pc code 50) 6 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (movR32Imm32Effect (π.pc code 50) 6 13 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movR64R64Effect (π.pc code 48) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR64R64Effect (π.pc code 48) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 49) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 50)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 49) (ForAllInputs (DataPushPre (π.pc code 49))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 50)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 50⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b12 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 10, RegMap.args (entryMap (live 12)) 55⟩)

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movR64R64Effect (π.pc code 45) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR64R64Effect (π.pc code 45) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 46) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 47)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 46) (ForAllInputs (DataPushPre (π.pc code 46))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 47)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 47⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (xorR32R32Effect (π.pc code 43) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (xorR32R32Effect (π.pc code 43) 2 3 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (leaR64Effect (π.pc code 40) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (leaR64Effect (π.pc code 40) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 41) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 41) 2 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 58) (.out (π.pc code 42) (movzxR32M8Effect (π.pc code 42) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 42) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 42) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 58), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64M64Effect (π.pc code 37) 0 (.sib 12 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 37) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 37) 0 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 38) (cmpR64M64Effect (π.pc code 38) 0 (.sib 12 none 0 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 12] []) (.flag .ZF)) #v[55, 12]
    (.letOp (n := 58) (.exec (π.pc code 38) (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.sib 12 none 0 (.d32 0xb8)) s ((π.pc code 38) + BitVec.ofNat 64 8)) 8)) (cmpR64M64Effect (π.pc code 38) 0 (.sib 12 none 0 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 9, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 31) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 31) 8 (.sib 4 none 0 (.d8 0x60)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 32) (xorR32R32Effect (π.pc code 32) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (xorR32R32Effect (π.pc code 32) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 33) (xorR32R32Effect (π.pc code 33) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (xorR32R32Effect (π.pc code 33) 3 14 14) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 34) (xorR32R32Effect (π.pc code 34) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (xorR32R32Effect (π.pc code 34) 2 5 5) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 35) (xorR32R32Effect (π.pc code 35) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 63) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (xorR32R32Effect (π.pc code 35) 3 15 15) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 60), (6, 6), (8, 56), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 58), (15, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (xorR32R32Effect (π.pc code 27) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (xorR32R32Effect (π.pc code 27) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 28) (xorR32R32Effect (π.pc code 28) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (xorR32R32Effect (π.pc code 28) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 29) (cmpR32Imm8Effect (π.pc code 29) 3 0 0x2e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cmpR32Imm8Effect (π.pc code 29) 3 0 0x2e) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (leaR64Effect (π.pc code 23) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (leaR64Effect (π.pc code 23) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 24) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 24) 2 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 58) (.out (π.pc code 25) (movzxR32M8Effect (π.pc code 25) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 25) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 25) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64M64Effect (π.pc code 20) 0 (.sib 12 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 20) 0 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 21) (cmpR64M64Effect (π.pc code 21) 0 (.sib 12 none 0 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 12] []) (.flag .ZF)) #v[55, 12]
    (.letOp (n := 58) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.sib 12 none 0 (.d32 0xb8)) s ((π.pc code 21) + BitVec.ofNat 64 8)) 8)) (cmpR64M64Effect (π.pc code 21) 0 (.sib 12 none 0 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (cmpR32Imm8Effect (π.pc code 18) 3 0 0x30) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (cmpR32Imm8Effect (π.pc code 18) 3 0 0x30) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR32Imm32Effect (π.pc code 17) 6 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR32Imm32Effect (π.pc code 17) 6 13 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 16) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 17)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 16) (ForAllInputs (DataPushPre (π.pc code 16))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 17)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 17⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32R32Effect (π.pc code 1) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 2 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (xorR32R32Effect (π.pc code 4) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (xorR32R32Effect (π.pc code 4) 3 13 13) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 12 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[69, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[69, 3]
    (.letOp (n := 73) (.out (π.pc code 9) (subR64Imm32Effect (π.pc code 9) 4 0x2068) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (subR64Imm32Effect (π.pc code 9) 4 0x2068) (Reg.operands [.gpr 4] [])) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x58)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 10) 2 (.sib 4 none 0 (.d8 0x58))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 73]
    (.letOp (n := 76) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 11) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 73]
    (.letOp (n := 77) (.exec (π.pc code 12) (ForAllInputs (DataStorePre (π.pc code 12) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x54)) s ((π.pc code 12) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 12) 8 (.sib 4 none 0 (.d8 0x54))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 73]
    (.letOp (n := 78) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 13) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 13) 9 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 73]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) (.node (b127 π) .nil .nil) (.node (b191 π) .nil .nil)) (.node (b95 π) (.node
    (b159 π) .nil .nil) .nil)) (.node (b47 π) (.node (b79 π) (.node (b143 π) .nil .nil) (.node
    (b207 π) .nil .nil)) (.node (b111 π) (.node (b175 π) .nil .nil) .nil))) (.node (b23 π) (.node
    (b39 π) (.node (b71 π) (.node (b135 π) .nil .nil) (.node (b199 π) .nil .nil)) (.node (b103 π)
    (.node (b167 π) .nil .nil) .nil)) (.node (b55 π) (.node (b87 π) (.node
    (b151 π) .nil .nil) .nil) (.node (b119 π) (.node (b183 π) .nil .nil) .nil)))) (.node (b11 π)
    (.node (b19 π) (.node (b35 π) (.node (b67 π) (.node (b131 π) .nil .nil) (.node
    (b195 π) .nil .nil)) (.node (b99 π) (.node (b163 π) .nil .nil) .nil)) (.node (b51 π) (.node
    (b83 π) (.node (b147 π) .nil .nil) .nil) (.node (b115 π) (.node (b179 π) .nil .nil) .nil)))
    (.node (b27 π) (.node (b43 π) (.node (b75 π) (.node (b139 π) .nil .nil) (.node
    (b203 π) .nil .nil)) (.node (b107 π) (.node (b171 π) .nil .nil) .nil)) (.node (b59 π) (.node
    (b91 π) (.node (b155 π) .nil .nil) .nil) (.node (b123 π) (.node (b187 π) .nil .nil) .nil)))))
    (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node (b33 π) (.node (b65 π) (.node
    (b129 π) .nil .nil) (.node (b193 π) .nil .nil)) (.node (b97 π) (.node
    (b161 π) .nil .nil) .nil)) (.node (b49 π) (.node (b81 π) (.node (b145 π) .nil .nil) (.node
    (b209 π) .nil .nil)) (.node (b113 π) (.node (b177 π) .nil .nil) .nil))) (.node (b25 π) (.node
    (b41 π) (.node (b73 π) (.node (b137 π) .nil .nil) (.node (b201 π) .nil .nil)) (.node (b105 π)
    (.node (b169 π) .nil .nil) .nil)) (.node (b57 π) (.node (b89 π) (.node
    (b153 π) .nil .nil) .nil) (.node (b121 π) (.node (b185 π) .nil .nil) .nil)))) (.node (b13 π)
    (.node (b21 π) (.node (b37 π) (.node (b69 π) (.node (b133 π) .nil .nil) (.node
    (b197 π) .nil .nil)) (.node (b101 π) (.node (b165 π) .nil .nil) .nil)) (.node (b53 π) (.node
    (b85 π) (.node (b149 π) .nil .nil) .nil) (.node (b117 π) (.node (b181 π) .nil .nil) .nil)))
    (.node (b29 π) (.node (b45 π) (.node (b77 π) (.node (b141 π) .nil .nil) (.node
    (b205 π) .nil .nil)) (.node (b109 π) (.node (b173 π) .nil .nil) .nil)) (.node (b61 π) (.node
    (b93 π) (.node (b157 π) .nil .nil) .nil) (.node (b125 π) (.node (b189 π) .nil .nil) .nil))))))
    (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) (.node (b64 π) (.node
    (b128 π) .nil .nil) (.node (b192 π) .nil .nil)) (.node (b96 π) (.node
    (b160 π) .nil .nil) .nil)) (.node (b48 π) (.node (b80 π) (.node (b144 π) .nil .nil) (.node
    (b208 π) .nil .nil)) (.node (b112 π) (.node (b176 π) .nil .nil) .nil))) (.node (b24 π) (.node
    (b40 π) (.node (b72 π) (.node (b136 π) .nil .nil) (.node (b200 π) .nil .nil)) (.node (b104 π)
    (.node (b168 π) .nil .nil) .nil)) (.node (b56 π) (.node (b88 π) (.node
    (b152 π) .nil .nil) .nil) (.node (b120 π) (.node (b184 π) .nil .nil) .nil)))) (.node (b12 π)
    (.node (b20 π) (.node (b36 π) (.node (b68 π) (.node (b132 π) .nil .nil) (.node
    (b196 π) .nil .nil)) (.node (b100 π) (.node (b164 π) .nil .nil) .nil)) (.node (b52 π) (.node
    (b84 π) (.node (b148 π) .nil .nil) .nil) (.node (b116 π) (.node (b180 π) .nil .nil) .nil)))
    (.node (b28 π) (.node (b44 π) (.node (b76 π) (.node (b140 π) .nil .nil) (.node
    (b204 π) .nil .nil)) (.node (b108 π) (.node (b172 π) .nil .nil) .nil)) (.node (b60 π) (.node
    (b92 π) (.node (b156 π) .nil .nil) .nil) (.node (b124 π) (.node (b188 π) .nil .nil) .nil)))))
    (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node (b34 π) (.node (b66 π) (.node
    (b130 π) .nil .nil) (.node (b194 π) .nil .nil)) (.node (b98 π) (.node
    (b162 π) .nil .nil) .nil)) (.node (b50 π) (.node (b82 π) (.node (b146 π) .nil .nil) (.node
    (b210 π) .nil .nil)) (.node (b114 π) (.node (b178 π) .nil .nil) .nil))) (.node (b26 π) (.node
    (b42 π) (.node (b74 π) (.node (b138 π) .nil .nil) (.node (b202 π) .nil .nil)) (.node (b106 π)
    (.node (b170 π) .nil .nil) .nil)) (.node (b58 π) (.node (b90 π) (.node
    (b154 π) .nil .nil) .nil) (.node (b122 π) (.node (b186 π) .nil .nil) .nil)))) (.node (b14 π)
    (.node (b22 π) (.node (b38 π) (.node (b70 π) (.node (b134 π) .nil .nil) (.node
    (b198 π) .nil .nil)) (.node (b102 π) (.node (b166 π) .nil .nil) .nil)) (.node (b54 π) (.node
    (b86 π) (.node (b150 π) .nil .nil) .nil) (.node (b118 π) (.node (b182 π) .nil .nil) .nil)))
    (.node (b30 π) (.node (b46 π) (.node (b78 π) (.node (b142 π) .nil .nil) (.node
    (b206 π) .nil .nil)) (.node (b110 π) (.node (b174 π) .nil .nil) .nil)) (.node (b62 π) (.node
    (b94 π) (.node (b158 π) .nil .nil) .nil) (.node (b126 π) (.node (b190 π) .nil .nil) .nil)))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"decfloat", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40cd00 : Nat := 0
noncomputable abbrev block_0x40cd2d : Nat := 1
noncomputable abbrev block_0x40cd35 : Nat := 2
noncomputable abbrev block_0x40cd3b : Nat := 3
noncomputable abbrev block_0x40cd40 : Nat := 4
noncomputable abbrev block_0x40cd4f : Nat := 5
noncomputable abbrev block_0x40cd5d : Nat := 6
noncomputable abbrev block_0x40cd66 : Nat := 7
noncomputable abbrev block_0x40cd7e : Nat := 8
noncomputable abbrev block_0x40cd8d : Nat := 9
noncomputable abbrev block_0x40cd99 : Nat := 10
noncomputable abbrev block_0x40cd9d : Nat := 11
noncomputable abbrev block_0x40cda5 : Nat := 12
noncomputable abbrev block_0x40cda7 : Nat := 13
noncomputable abbrev block_0x40cdaf : Nat := 14
noncomputable abbrev block_0x40cdb5 : Nat := 15
noncomputable abbrev block_0x40cdba : Nat := 16
noncomputable abbrev block_0x40cdcd : Nat := 17
noncomputable abbrev block_0x40cddb : Nat := 18
noncomputable abbrev block_0x40cde2 : Nat := 19
noncomputable abbrev block_0x40cdeb : Nat := 20
noncomputable abbrev block_0x40cdf8 : Nat := 21
noncomputable abbrev block_0x40ce06 : Nat := 22
noncomputable abbrev block_0x40ce22 : Nat := 23
noncomputable abbrev block_0x40ce30 : Nat := 24
noncomputable abbrev block_0x40ce41 : Nat := 25
noncomputable abbrev block_0x40ce46 : Nat := 26
noncomputable abbrev block_0x40ce54 : Nat := 27
noncomputable abbrev block_0x40ce63 : Nat := 28
noncomputable abbrev block_0x40ce6f : Nat := 29
noncomputable abbrev block_0x40ce7b : Nat := 30
noncomputable abbrev block_0x40ce80 : Nat := 31
noncomputable abbrev block_0x40ce88 : Nat := 32
noncomputable abbrev block_0x40ce92 : Nat := 33
noncomputable abbrev block_0x40cea2 : Nat := 34
noncomputable abbrev block_0x40ceac : Nat := 35
noncomputable abbrev block_0x40cebb : Nat := 36
noncomputable abbrev block_0x40cec9 : Nat := 37
noncomputable abbrev block_0x40cecd : Nat := 38
noncomputable abbrev block_0x40ced8 : Nat := 39
noncomputable abbrev block_0x40cede : Nat := 40
noncomputable abbrev block_0x40ceea : Nat := 41
noncomputable abbrev block_0x40ceef : Nat := 42
noncomputable abbrev block_0x40cef5 : Nat := 43
noncomputable abbrev block_0x40cf02 : Nat := 44
noncomputable abbrev block_0x40cf10 : Nat := 45
noncomputable abbrev block_0x40cf2a : Nat := 46
noncomputable abbrev block_0x40cf3a : Nat := 47
noncomputable abbrev block_0x40cf3e : Nat := 48
noncomputable abbrev block_0x40cf43 : Nat := 49
noncomputable abbrev block_0x40cf50 : Nat := 50
noncomputable abbrev block_0x40cf59 : Nat := 51
noncomputable abbrev block_0x40cf62 : Nat := 52
noncomputable abbrev block_0x40cf6b : Nat := 53
noncomputable abbrev block_0x40cf74 : Nat := 54
noncomputable abbrev block_0x40cf80 : Nat := 55
noncomputable abbrev block_0x40cf89 : Nat := 56
noncomputable abbrev block_0x40cf93 : Nat := 57
noncomputable abbrev block_0x40cf97 : Nat := 58
noncomputable abbrev block_0x40cfa9 : Nat := 59
noncomputable abbrev block_0x40cfb2 : Nat := 60
noncomputable abbrev block_0x40cfc0 : Nat := 61
noncomputable abbrev block_0x40cfd1 : Nat := 62
noncomputable abbrev block_0x40cffb : Nat := 63
noncomputable abbrev block_0x40d02a : Nat := 64
noncomputable abbrev block_0x40d03a : Nat := 65
noncomputable abbrev block_0x40d04d : Nat := 66
noncomputable abbrev block_0x40d055 : Nat := 67
noncomputable abbrev block_0x40d063 : Nat := 68
noncomputable abbrev block_0x40d065 : Nat := 69
noncomputable abbrev block_0x40d06d : Nat := 70
noncomputable abbrev block_0x40d072 : Nat := 71
noncomputable abbrev block_0x40d078 : Nat := 72
noncomputable abbrev block_0x40d082 : Nat := 73
noncomputable abbrev block_0x40d086 : Nat := 74
noncomputable abbrev block_0x40d0a0 : Nat := 75
noncomputable abbrev block_0x40d0b2 : Nat := 76
noncomputable abbrev block_0x40d0b7 : Nat := 77
noncomputable abbrev block_0x40d0cd : Nat := 78
noncomputable abbrev block_0x40d0d2 : Nat := 79
noncomputable abbrev block_0x40d0e8 : Nat := 80
noncomputable abbrev block_0x40d0f6 : Nat := 81
noncomputable abbrev block_0x40d102 : Nat := 82
noncomputable abbrev block_0x40d111 : Nat := 83
noncomputable abbrev block_0x40d120 : Nat := 84
noncomputable abbrev block_0x40d12f : Nat := 85
noncomputable abbrev block_0x40d13e : Nat := 86
noncomputable abbrev block_0x40d14d : Nat := 87
noncomputable abbrev block_0x40d156 : Nat := 88
noncomputable abbrev block_0x40d15b : Nat := 89
noncomputable abbrev block_0x40d173 : Nat := 90
noncomputable abbrev block_0x40d17f : Nat := 91
noncomputable abbrev block_0x40d1a3 : Nat := 92
noncomputable abbrev block_0x40d1b5 : Nat := 93
noncomputable abbrev block_0x40d200 : Nat := 94
noncomputable abbrev block_0x40d208 : Nat := 95
noncomputable abbrev block_0x40d20d : Nat := 96
noncomputable abbrev block_0x40d233 : Nat := 97
noncomputable abbrev block_0x40d237 : Nat := 98
noncomputable abbrev block_0x40d248 : Nat := 99
noncomputable abbrev block_0x40d24d : Nat := 100
noncomputable abbrev block_0x40d259 : Nat := 101
noncomputable abbrev block_0x40d263 : Nat := 102
noncomputable abbrev block_0x40d274 : Nat := 103
noncomputable abbrev block_0x40d285 : Nat := 104
noncomputable abbrev block_0x40d28a : Nat := 105
noncomputable abbrev block_0x40d293 : Nat := 106
noncomputable abbrev block_0x40d2ac : Nat := 107
noncomputable abbrev block_0x40d2ca : Nat := 108
noncomputable abbrev block_0x40d2cf : Nat := 109
noncomputable abbrev block_0x40d2dc : Nat := 110
noncomputable abbrev block_0x40d2e7 : Nat := 111
noncomputable abbrev block_0x40d2eb : Nat := 112
noncomputable abbrev block_0x40d2ef : Nat := 113
noncomputable abbrev block_0x40d2f5 : Nat := 114
noncomputable abbrev block_0x40d2ff : Nat := 115
noncomputable abbrev block_0x40d303 : Nat := 116
noncomputable abbrev block_0x40d313 : Nat := 117
noncomputable abbrev block_0x40d327 : Nat := 118
noncomputable abbrev block_0x40d32e : Nat := 119
noncomputable abbrev block_0x40d334 : Nat := 120
noncomputable abbrev block_0x40d33a : Nat := 121
noncomputable abbrev block_0x40d344 : Nat := 122
noncomputable abbrev block_0x40d361 : Nat := 123
noncomputable abbrev block_0x40d36a : Nat := 124
noncomputable abbrev block_0x40d38c : Nat := 125
noncomputable abbrev block_0x40d3b3 : Nat := 126
noncomputable abbrev block_0x40d3e7 : Nat := 127
noncomputable abbrev block_0x40d3ee : Nat := 128
noncomputable abbrev block_0x40d3f7 : Nat := 129
noncomputable abbrev block_0x40d407 : Nat := 130
noncomputable abbrev block_0x40d41c : Nat := 131
noncomputable abbrev block_0x40d440 : Nat := 132
noncomputable abbrev block_0x40d457 : Nat := 133
noncomputable abbrev block_0x40d47b : Nat := 134
noncomputable abbrev block_0x40d491 : Nat := 135
noncomputable abbrev block_0x40d4a0 : Nat := 136
noncomputable abbrev block_0x40d4af : Nat := 137
noncomputable abbrev block_0x40d4b3 : Nat := 138
noncomputable abbrev block_0x40d4c2 : Nat := 139
noncomputable abbrev block_0x40d4c6 : Nat := 140
noncomputable abbrev block_0x40d4c8 : Nat := 141
noncomputable abbrev block_0x40d4e6 : Nat := 142
noncomputable abbrev block_0x40d4e8 : Nat := 143
noncomputable abbrev block_0x40d4f8 : Nat := 144
noncomputable abbrev block_0x40d4fa : Nat := 145
noncomputable abbrev block_0x40d4fe : Nat := 146
noncomputable abbrev block_0x40d504 : Nat := 147
noncomputable abbrev block_0x40d508 : Nat := 148
noncomputable abbrev block_0x40d52d : Nat := 149
noncomputable abbrev block_0x40d52f : Nat := 150
noncomputable abbrev block_0x40d53d : Nat := 151
noncomputable abbrev block_0x40d544 : Nat := 152
noncomputable abbrev block_0x40d561 : Nat := 153
noncomputable abbrev block_0x40d57f : Nat := 154
noncomputable abbrev block_0x40d59e : Nat := 155
noncomputable abbrev block_0x40d5c0 : Nat := 156
noncomputable abbrev block_0x40d5c8 : Nat := 157
noncomputable abbrev block_0x40d5cd : Nat := 158
noncomputable abbrev block_0x40d5ee : Nat := 159
noncomputable abbrev block_0x40d5f2 : Nat := 160
noncomputable abbrev block_0x40d606 : Nat := 161
noncomputable abbrev block_0x40d60b : Nat := 162
noncomputable abbrev block_0x40d61d : Nat := 163
noncomputable abbrev block_0x40d628 : Nat := 164
noncomputable abbrev block_0x40d62d : Nat := 165
noncomputable abbrev block_0x40d639 : Nat := 166
noncomputable abbrev block_0x40d63e : Nat := 167
noncomputable abbrev block_0x40d64b : Nat := 168
noncomputable abbrev block_0x40d656 : Nat := 169
noncomputable abbrev block_0x40d65d : Nat := 170
noncomputable abbrev block_0x40d66c : Nat := 171
noncomputable abbrev block_0x40d676 : Nat := 172
noncomputable abbrev block_0x40d680 : Nat := 173
noncomputable abbrev block_0x40d68a : Nat := 174
noncomputable abbrev block_0x40d69b : Nat := 175
noncomputable abbrev block_0x40d6a8 : Nat := 176
noncomputable abbrev block_0x40d6bb : Nat := 177
noncomputable abbrev block_0x40d6c0 : Nat := 178
noncomputable abbrev block_0x40d6cf : Nat := 179
noncomputable abbrev block_0x40d6e7 : Nat := 180
noncomputable abbrev block_0x40d6f0 : Nat := 181
noncomputable abbrev block_0x40d701 : Nat := 182
noncomputable abbrev block_0x40d705 : Nat := 183
noncomputable abbrev block_0x40d707 : Nat := 184
noncomputable abbrev block_0x40d71e : Nat := 185
noncomputable abbrev block_0x40d72d : Nat := 186
noncomputable abbrev block_0x40d746 : Nat := 187
noncomputable abbrev block_0x40d76e : Nat := 188
noncomputable abbrev block_0x40d790 : Nat := 189
noncomputable abbrev block_0x40d796 : Nat := 190
noncomputable abbrev block_0x40d7a3 : Nat := 191
noncomputable abbrev block_0x40d7c2 : Nat := 192
noncomputable abbrev block_0x40d7df : Nat := 193
noncomputable abbrev block_0x40d7e3 : Nat := 194
noncomputable abbrev block_0x40d7e8 : Nat := 195
noncomputable abbrev block_0x40d801 : Nat := 196
noncomputable abbrev block_0x40d80c : Nat := 197
noncomputable abbrev block_0x40d80e : Nat := 198
noncomputable abbrev block_0x40d810 : Nat := 199
noncomputable abbrev block_0x40d818 : Nat := 200
noncomputable abbrev block_0x40d826 : Nat := 201
noncomputable abbrev block_0x40d838 : Nat := 202
noncomputable abbrev block_0x40d83d : Nat := 203
noncomputable abbrev block_0x40d841 : Nat := 204
noncomputable abbrev block_0x40d843 : Nat := 205
noncomputable abbrev block_0x40d848 : Nat := 206
noncomputable abbrev block_0x40d84d : Nat := 207
noncomputable abbrev block_0x40d858 : Nat := 208
noncomputable abbrev block_0x40d861 : Nat := 209
noncomputable abbrev block_0x40d870 : Nat := 210

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 211 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 211 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.decfloat
