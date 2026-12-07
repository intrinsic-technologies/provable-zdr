/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import LinuxUserProofs.Lift.X87
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bt
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__floatscan

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x83, 0xFE, 0x02, 0x0F, 0x87, 0x8B, 0x0A, 0x00, 0x00, 0x41, 0x57, 0x89, 0xF6, 0x48, 0x8D, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x89, 0xD5, 0x53, 0x48, 0x89,
    0xFB, 0x48, 0x83, 0xEC, 0x68, 0x44, 0x8B, 0x2C, 0xB0, 0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x44, 0x8B, 0x34, 0xB0, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90,
    0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x9D, 0x01, 0x00,
    0x00, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x30, 0x8D, 0x46, 0xF7, 0x83,
    0xF8, 0x04, 0x76, 0xDC, 0x83, 0xFE, 0x20, 0x74, 0xD7, 0x8D, 0x46, 0xD5, 0x41, 0xBC, 0x01, 0x00,
    0x00, 0x00, 0x83, 0xE0, 0xFD, 0x75, 0x29, 0x31, 0xC0, 0x83, 0xFE, 0x2D, 0x0F, 0x94, 0xC0, 0x01,
    0xC0, 0x41, 0x29, 0xC4, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x0F,
    0x84, 0x74, 0x01, 0x00, 0x00, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x30,
    0x89, 0xF0, 0x83, 0xC8, 0x20, 0x83, 0xF8, 0x69, 0x0F, 0x85, 0x9D, 0x08, 0x00, 0x00, 0x48, 0x8B,
    0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x59, 0x01, 0x00, 0x00, 0x48,
    0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x30, 0x83, 0xCE, 0x20, 0x83, 0xFE, 0x6E,
    0x0F, 0x85, 0x5F, 0x09, 0x00, 0x00, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00,
    0x00, 0x0F, 0x84, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F,
    0xB6, 0x30, 0x83, 0xCE, 0x20, 0x83, 0xFE, 0x66, 0x0F, 0x85, 0x37, 0x09, 0x00, 0x00, 0x48, 0x8B,
    0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x27, 0x01, 0x00, 0x00, 0x48,
    0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x83, 0xC8, 0x20, 0x83, 0xF8, 0x69,
    0x0F, 0x85, 0x56, 0x09, 0x00, 0x00, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00,
    0x00, 0x0F, 0x84, 0x0C, 0x01, 0x00, 0x00, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F,
    0xB6, 0x00, 0x83, 0xC8, 0x20, 0x83, 0xF8, 0x6E, 0x0F, 0x85, 0xDF, 0x08, 0x00, 0x00, 0x48, 0x8B,
    0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0xF1, 0x00, 0x00, 0x00, 0x48,
    0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x83, 0xC8, 0x20, 0x83, 0xF8, 0x69,
    0x0F, 0x85, 0xEA, 0x08, 0x00, 0x00, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00,
    0x00, 0x0F, 0x84, 0xD6, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F,
    0xB6, 0x00, 0x83, 0xC8, 0x20, 0x83, 0xF8, 0x74, 0x0F, 0x85, 0xD0, 0x08, 0x00, 0x00, 0x48, 0x8B,
    0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0xBB, 0x00, 0x00, 0x00, 0x48,
    0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x83, 0xC8, 0x20, 0x83, 0xF8, 0x79,
    0x0F, 0x85, 0x59, 0x08, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC0, 0xF3, 0x41, 0x0F, 0x2A, 0xC4, 0xF3,
    0x0F, 0x59, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x11, 0x04, 0x24, 0xD9, 0x04, 0x24, 0x48,
    0x83, 0xC4, 0x68, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0x48, 0x89,
    0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x89, 0xC6, 0x8D, 0x40, 0xF7, 0x83, 0xF8, 0x04, 0x0F, 0x87,
    0x60, 0xFE, 0xFF, 0xFF, 0xE9, 0x37, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x89, 0xC6, 0xE9, 0x88, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x89, 0xC6, 0xE9, 0xA3, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x89,
    0xC6, 0xE9, 0xBC, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0xD7,
    0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0xF2, 0xFE, 0xFF, 0xFF,
    0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x0D, 0xFF, 0xFF, 0xFF, 0x48, 0x89, 0xDF,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x28, 0xFF, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xE9, 0x43, 0xFF, 0xFF, 0xFF, 0xBA, 0x04, 0x00, 0x00, 0x00, 0x48, 0x83, 0xBB, 0xC0,
    0x00, 0x00, 0x00, 0x00, 0x0F, 0x88, 0x3C, 0xFF, 0xFF, 0xFF, 0x48, 0x83, 0x6B, 0x08, 0x01, 0x48,
    0x8B, 0x43, 0x08, 0x48, 0x83, 0xFA, 0x04, 0x74, 0x23, 0x48, 0x8D, 0x4A, 0xFE, 0x48, 0x83, 0xFA,
    0x05, 0x74, 0x26, 0x48, 0x8D, 0x50, 0xFC, 0x48, 0x83, 0xE8, 0x03, 0x48, 0x83, 0xF9, 0x04, 0x48,
    0x0F, 0x45, 0xC2, 0x48, 0x89, 0x43, 0x08, 0xE9, 0x0A, 0xFF, 0xFF, 0xFF, 0x48, 0x83, 0xE8, 0x01,
    0x48, 0x89, 0x43, 0x08, 0xE9, 0xFD, 0xFE, 0xFF, 0xFF, 0x48, 0x83, 0xE8, 0x02, 0x48, 0x89, 0x43,
    0x08, 0xE9, 0xF0, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x90,
    0x06, 0x00, 0x00, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0xAB, 0x06, 0x00, 0x00,
    0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x83, 0xF8, 0x28, 0x0F, 0x95, 0xC0, 0xE9, 0xC3,
    0x06, 0x00, 0x00, 0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x05, 0x48, 0x83, 0x6B,
    0x08, 0x01, 0xD9, 0x05, 0x00, 0x00, 0x00, 0x00, 0xE9, 0xC2, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xDF,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0xC6, 0x06, 0x00, 0x00, 0x83, 0xF8, 0x2F, 0x0F, 0x8F, 0xE6,
    0x06, 0x00, 0x00, 0x83, 0xF8, 0x29, 0x74, 0xDA, 0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00,
    0x78, 0x1E, 0x48, 0x83, 0x6B, 0x08, 0x01, 0x85, 0xED, 0x0F, 0x84, 0xF5, 0x06, 0x00, 0x00, 0x41,
    0xF6, 0xC4, 0x01, 0x74, 0x39, 0x48, 0x83, 0x6B, 0x08, 0x01, 0x49, 0x83, 0xEC, 0x01, 0xEB, 0x2E,
    0x85, 0xED, 0x75, 0xAE, 0xE9, 0xDB, 0x06, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90,
    0x48, 0x83, 0x6B, 0x08, 0x01, 0x49, 0x83, 0xEC, 0x02, 0x48, 0x83, 0x6B, 0x08, 0x01, 0x4D, 0x85,
    0xE4, 0x75, 0xED, 0xE9, 0x7A, 0xFF, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0x89, 0x34, 0x24, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x8B, 0x34, 0x24, 0xE9, 0x63, 0x05, 0x00, 0x00, 0x48, 0x8B, 0x43, 0x08, 0x48,
    0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x74, 0x0F, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08,
    0x0F, 0xB6, 0x00, 0x31, 0xF6, 0xEB, 0x17, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB,
    0xF2, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0x83, 0xF8,
    0x30, 0x75, 0x1A, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xE1,
    0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0xEB, 0xDC, 0x45, 0x31, 0xC9]

noncomputable def bytes1 : List UInt8 :=
  [0x45, 0x31, 0xD2, 0x83, 0xF8, 0x2E, 0x74, 0x16, 0xD9, 0xE8, 0xC7, 0x44, 0x24, 0x5C, 0x00, 0x00,
    0x00, 0x00, 0x31, 0xC9, 0x45, 0x31, 0xFF, 0xD9, 0xEE, 0xE9, 0xAD, 0x00, 0x00, 0x00, 0x48, 0x8B,
    0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x74, 0x10, 0x48, 0x8D, 0x50, 0x01, 0x48,
    0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x45, 0x31, 0xC9, 0xEB, 0x29, 0x48, 0x89, 0xDF, 0x89, 0x34,
    0x24, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x34, 0x24, 0xEB, 0xEB, 0x48, 0x89, 0xDF, 0x4C, 0x89,
    0x0C, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x0C, 0x24, 0x49, 0x83, 0xE9, 0x01, 0xBE,
    0x01, 0x00, 0x00, 0x00, 0x83, 0xF8, 0x30, 0x75, 0x1A, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83,
    0xB8, 0x00, 0x00, 0x00, 0x74, 0xD5, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6,
    0x00, 0xEB, 0xD8, 0x41, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xE9, 0x7A, 0xFF, 0xFF, 0xFF, 0x83, 0xF8,
    0x2E, 0x74, 0x58, 0x83, 0xEF, 0x57, 0x83, 0xF8, 0x39, 0x0F, 0x4F, 0xD7, 0x48, 0x83, 0xF9, 0x07,
    0x7F, 0x5D, 0x41, 0xC1, 0xE7, 0x04, 0x46, 0x8D, 0x3C, 0x3A, 0x48, 0x83, 0xC1, 0x01, 0xBE, 0x01,
    0x00, 0x00, 0x00, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x74, 0x7E,
    0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x8D, 0x50, 0xD0, 0x83, 0xFA,
    0x09, 0x76, 0xC9, 0x89, 0xC7, 0x83, 0xCF, 0x20, 0x44, 0x8D, 0x5F, 0x9F, 0x41, 0x83, 0xFB, 0x05,
    0x76, 0xAC, 0x83, 0xF8, 0x2E, 0x0F, 0x85, 0x94, 0x00, 0x00, 0x00, 0x45, 0x85, 0xD2, 0x0F, 0x85,
    0x12, 0x03, 0x00, 0x00, 0x49, 0x89, 0xC9, 0x41, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xEB, 0xB4, 0x48,
    0x83, 0xF9, 0x10, 0x7F, 0x16, 0xD9, 0xC9, 0xD8, 0x0D, 0x03, 0x5A, 0x00, 0x00, 0x89, 0x14, 0x24,
    0xDB, 0x04, 0x24, 0xD8, 0xC9, 0xDE, 0xC2, 0xD9, 0xC9, 0xEB, 0x8F, 0x85, 0xD2, 0x74, 0x8B, 0x8B,
    0x74, 0x24, 0x5C, 0x85, 0xF6, 0x75, 0x83, 0xD9, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x44, 0x24,
    0x5C, 0x01, 0x00, 0x00, 0x00, 0xD8, 0xCA, 0xDE, 0xC1, 0xE9, 0x6C, 0xFF, 0xFF, 0xFF, 0xDB, 0x7C,
    0x24, 0x30, 0x48, 0x89, 0xDF, 0x4C, 0x89, 0x4C, 0x24, 0x50, 0x89, 0x74, 0x24, 0x4C, 0xDB, 0x7C,
    0x24, 0x20, 0x48, 0x89, 0x4C, 0x24, 0x10, 0x44, 0x89, 0x14, 0x24, 0xE8, 0x71, 0x05, 0x00, 0x00,
    0x44, 0x8B, 0x14, 0x24, 0xDB, 0x6C, 0x24, 0x20, 0x48, 0x8B, 0x4C, 0x24, 0x10, 0xDB, 0x6C, 0x24,
    0x30, 0x8B, 0x74, 0x24, 0x4C, 0x4C, 0x8B, 0x4C, 0x24, 0x50, 0xE9, 0x4C, 0xFF, 0xFF, 0xFF, 0xDD,
    0xD9, 0x85, 0xF6, 0x74, 0x28, 0x45, 0x85, 0xD2, 0x4C, 0x0F, 0x44, 0xC9, 0x48, 0x83, 0xF9, 0x07,
    0x0F, 0x8F, 0xDD, 0x02, 0x00, 0x00, 0x41, 0xC1, 0xE7, 0x04, 0x48, 0x8D, 0x41, 0x01, 0x48, 0x83,
    0xF9, 0x07, 0x0F, 0x85, 0x81, 0x02, 0x00, 0x00, 0xE9, 0xC6, 0x02, 0x00, 0x00, 0xDD, 0xD8, 0x48,
    0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x1E, 0x80, 0x7C, 0x24, 0x5B, 0x00, 0x48, 0x8B,
    0x43, 0x08, 0x74, 0x1C, 0x45, 0x85, 0xD2, 0x0F, 0x85, 0x13, 0x03, 0x00, 0x00, 0x48, 0x83, 0xE8,
    0x02, 0x48, 0x89, 0x43, 0x08, 0xEB, 0x1F, 0x80, 0x7C, 0x24, 0x5B, 0x00, 0x75, 0x18, 0xEB, 0x08,
    0x48, 0x83, 0xE8, 0x01, 0x48, 0x89, 0x43, 0x08, 0x31, 0xF6, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xEB, 0x02, 0xDD, 0xD8, 0x66, 0x0F, 0xEF, 0xC9, 0x66, 0x0F, 0xEF, 0xC0, 0xF2, 0x41,
    0x0F, 0x2A, 0xCC, 0xF2, 0x0F, 0x59, 0xC8, 0xF2, 0x0F, 0x11, 0x0C, 0x24, 0xDD, 0x04, 0x24, 0xE9,
    0xCB, 0xFB, 0xFF, 0xFF, 0x41, 0xC1, 0xE7, 0x04, 0xE9, 0x56, 0x02, 0x00, 0x00, 0x41, 0xC1, 0xE7,
    0x08, 0xE9, 0x4D, 0x02, 0x00, 0x00, 0x41, 0xC1, 0xE7, 0x0C, 0xE9, 0x44, 0x02, 0x00, 0x00, 0x41,
    0xC1, 0xE7, 0x10, 0xE9, 0x3B, 0x02, 0x00, 0x00, 0x41, 0xC1, 0xE7, 0x14, 0xE9, 0x32, 0x02, 0x00,
    0x00, 0x89, 0xEE, 0x48, 0x89, 0xDF, 0x4C, 0x89, 0x4C, 0x24, 0x10, 0xDB, 0x3C, 0x24, 0xE8, 0x63,
    0xEC, 0xFF, 0xFF, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x4C, 0x24, 0x10, 0xDB, 0x2C, 0x24,
    0x48, 0xC1, 0xE2, 0x3F, 0x48, 0x39, 0xD0, 0x0F, 0x85, 0x20, 0x02, 0x00, 0x00, 0x80, 0x7C, 0x24,
    0x5B, 0x00, 0x0F, 0x85, 0x04, 0x02, 0x00, 0x00, 0xDD, 0xD8, 0xE9, 0xD0, 0x03, 0x00, 0x00, 0xDD,
    0xD8, 0xE8, 0xCB, 0xEB, 0xFF, 0xFF, 0x44, 0x89, 0x24, 0x24, 0xDB, 0x04, 0x24, 0xC7, 0x00, 0x22,
    0x00, 0x00, 0x00, 0xDB, 0x2D, 0xD7, 0x57, 0x00, 0x00, 0xDC, 0xC9, 0xDE, 0xC9, 0xE9, 0x3D, 0xFB,
    0xFF, 0xFF, 0xDD, 0xD8, 0xE8, 0xA8, 0xEB, 0xFF, 0xFF, 0x44, 0x89, 0x24, 0x24, 0xDB, 0x04, 0x24,
    0xC7, 0x00, 0x22, 0x00, 0x00, 0x00, 0xDB, 0x2D, 0xC4, 0x57, 0x00, 0x00, 0xDC, 0xC9, 0xDE, 0xC9,
    0xE9, 0x1A, 0xFB, 0xFF, 0xFF, 0xD9, 0xC9, 0xD8, 0xC0, 0xD9, 0xC9, 0x48, 0x83, 0xEB, 0x01, 0x45,
    0x85, 0xFF, 0x78, 0x1F, 0xD9, 0x05, 0x00, 0x00, 0x00, 0x00, 0xD9, 0xCA, 0x45, 0x01, 0xFF, 0xDB,
    0xF2, 0xDD, 0xDA, 0x72, 0xE0, 0xD9, 0xC1, 0x41, 0x83, 0xC7, 0x01, 0xD8, 0xE1, 0xDE, 0xC2, 0xD9,
    0xC9, 0xEB, 0xD6, 0xDD, 0xD8, 0x48, 0x8D, 0x43, 0x20, 0x49, 0x63, 0xCE, 0x49, 0x63, 0xD5, 0x48,
    0x29, 0xC8, 0x48, 0x39, 0xC2, 0x7E, 0x10, 0x41, 0x89, 0xDD, 0x45, 0x29, 0xF5, 0x41, 0x83, 0xC5,
    0x20, 0x0F, 0x88, 0x85, 0x00, 0x00, 0x00, 0x41, 0x83, 0xFD, 0x3F, 0x0F, 0x8F, 0x80, 0x00, 0x00,
    0x00, 0xDB, 0x7C, 0x24, 0x20, 0xF2, 0x0F, 0x10, 0x05, 0x0B, 0x58, 0x00, 0x00, 0xBF, 0x5F, 0x00,
    0x00, 0x00, 0x44, 0x29, 0xEF, 0x44, 0x89, 0x24, 0x24, 0xDB, 0x04, 0x24, 0xDB, 0x7C, 0x24, 0x10,
    0xE8, 0x9B, 0x0A, 0x00, 0x00, 0xDB, 0x6C, 0x24, 0x10, 0x48, 0x83, 0xEC, 0x20, 0xF2, 0x0F, 0x11,
    0x44, 0x24, 0x20, 0xDB, 0x7C, 0x24, 0x10, 0xDD, 0x44, 0x24, 0x20, 0xDB, 0x3C, 0x24, 0xE8, 0xC9,
    0x09, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x20, 0x41, 0x83, 0xFD, 0x1F, 0xDB, 0x6C, 0x24, 0x10, 0xDB,
    0x6C, 0x24, 0x20, 0x7F, 0x37, 0xD9, 0xEE, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xD9, 0xC0, 0xDF, 0xEA,
    0x0F, 0x9A, 0xC0, 0x0F, 0x45, 0xC2, 0x84, 0xC0, 0x74, 0x28, 0x41, 0xF6, 0xC7, 0x01, 0x75, 0x2A,
    0xDD, 0xD9, 0xD9, 0xCA, 0xD9, 0xC9, 0x41, 0x83, 0xC7, 0x01, 0xEB, 0x24, 0x45, 0x31, 0xED, 0xEB,
    0x80, 0xD9, 0xEE, 0x44, 0x89, 0x24, 0x24, 0xDB, 0x04, 0x24, 0xEB, 0x14, 0xD9, 0xCA, 0xD9, 0xC9,
    0xEB, 0x0E, 0xDD, 0xD8, 0xD9, 0xCA, 0xD9, 0xC9, 0xEB, 0x06, 0xDD, 0xD8, 0xD9, 0xCA, 0xD9, 0xC9,
    0xDC, 0xCA, 0x45, 0x89, 0xF8, 0x4C, 0x89, 0x04, 0x24, 0xDF, 0x2C, 0x24, 0xDE, 0xC9, 0xD8, 0xC1,
    0xDE, 0xC2, 0xDE, 0xE9, 0xD9, 0xEE, 0xD9, 0xC9, 0xDB, 0xE9, 0xDD, 0xD9, 0x7A, 0x13, 0x75, 0x11,
    0xDB, 0x3C, 0x24, 0xE8, 0x69, 0xEA, 0xFF, 0xFF, 0xDB, 0x2C, 0x24, 0xC7, 0x00, 0x22, 0x00, 0x00,
    0x00, 0x48, 0x83, 0xEC, 0x10, 0x89, 0xDF, 0xDB, 0x3C, 0x24, 0xE8, 0x6C, 0x0A, 0x00, 0x00, 0x58]

noncomputable def bytes2 : List UInt8 :=
  [0x5A, 0xE9, 0xD9, 0xF9, 0xFF, 0xFF, 0xDD, 0xD9, 0x85, 0xF6, 0x0F, 0x84, 0xB1, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xF9, 0x07, 0x7F, 0x66, 0x41, 0xC1, 0xE7, 0x04, 0x48, 0x8D, 0x41, 0x01, 0xBF, 0x2E,
    0x00, 0x00, 0x00, 0x48, 0x83, 0xF9, 0x07, 0x74, 0x53, 0x48, 0x83, 0xF8, 0x07, 0x0F, 0x84, 0xE1,
    0xFD, 0xFF, 0xFF, 0x48, 0x83, 0xF8, 0x06, 0x0F, 0x84, 0xE0, 0xFD, 0xFF, 0xFF, 0x48, 0x83, 0xF8,
    0x05, 0x0F, 0x84, 0xDF, 0xFD, 0xFF, 0xFF, 0x48, 0x83, 0xF8, 0x04, 0x0F, 0x84, 0xDE, 0xFD, 0xFF,
    0xFF, 0x48, 0x8D, 0x50, 0x05, 0x48, 0x83, 0xF8, 0x03, 0x0F, 0x84, 0xD9, 0xFD, 0xFF, 0xFF, 0x45,
    0x89, 0xF8, 0x31, 0xC0, 0x41, 0xC1, 0xE0, 0x18, 0x48, 0x83, 0xFA, 0x06, 0x41, 0x0F, 0x45, 0xC0,
    0x41, 0x89, 0xC7, 0x83, 0xFF, 0x70, 0x0F, 0x84, 0xC5, 0xFD, 0xFF, 0xFF, 0x48, 0x83, 0xBB, 0xC0,
    0x00, 0x00, 0x00, 0x00, 0x78, 0x05, 0x48, 0x83, 0x6B, 0x08, 0x01, 0x31, 0xC0, 0x45, 0x85, 0xFF,
    0x0F, 0x84, 0x5E, 0xFD, 0xFF, 0xFF, 0x4A, 0x8D, 0x5C, 0x88, 0xE0, 0x44, 0x89, 0xF0, 0xF7, 0xD8,
    0x48, 0x98, 0x48, 0x39, 0xC3, 0x0F, 0x8F, 0xD4, 0xFD, 0xFF, 0xFF, 0x41, 0x8D, 0x46, 0x80, 0x48,
    0x98, 0x48, 0x39, 0xC3, 0x0F, 0x8C, 0xE8, 0xFD, 0xFF, 0xFF, 0xD9, 0xE8, 0xE9, 0x0E, 0xFE, 0xFF,
    0xFF, 0xDD, 0xD8, 0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x88, 0x06, 0xFD, 0xFF,
    0xFF, 0x80, 0x7C, 0x24, 0x5B, 0x00, 0x48, 0x8B, 0x43, 0x08, 0x0F, 0x84, 0x00, 0xFD, 0xFF, 0xFF,
    0x48, 0x83, 0xE8, 0x03, 0x48, 0x89, 0x43, 0x08, 0xE9, 0x09, 0xFD, 0xFF, 0xFF, 0x83, 0xFE, 0x30,
    0x75, 0x37, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x95,
    0xFA, 0xFF, 0xFF, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x83, 0xC8,
    0x20, 0x83, 0xF8, 0x78, 0x0F, 0x84, 0x91, 0xFA, 0xFF, 0xFF, 0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00,
    0x00, 0x00, 0x78, 0x05, 0x48, 0x83, 0x6B, 0x08, 0x01, 0x48, 0x83, 0xC4, 0x68, 0x41, 0x89, 0xE9,
    0x45, 0x89, 0xE0, 0x44, 0x89, 0xF1, 0x44, 0x89, 0xEA, 0x48, 0x89, 0xDF, 0x5B, 0x5D, 0x41, 0x5C,
    0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xE9, 0x00, 0x00, 0x00, 0x00, 0x85, 0xED, 0x0F, 0x95, 0x44,
    0x24, 0x5B, 0x83, 0xF8, 0x6E, 0x75, 0x96, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x39, 0x83, 0xB8, 0x00,
    0x00, 0x00, 0x0F, 0x84, 0x6E, 0xF9, 0xFF, 0xFF, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08,
    0x0F, 0xB6, 0x00, 0x83, 0xC8, 0x20, 0x83, 0xF8, 0x61, 0x0F, 0x85, 0xB6, 0x00, 0x00, 0x00, 0x48,
    0x8B, 0x43, 0x08, 0x48, 0x39, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x53, 0xF9, 0xFF, 0xFF,
    0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00, 0x83, 0xC8, 0x20, 0x83, 0xF8,
    0x6E, 0x0F, 0x85, 0x8E, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00,
    0x00, 0x00, 0x0F, 0x84, 0x38, 0xF9, 0xFF, 0xFF, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08,
    0x80, 0x38, 0x28, 0x0F, 0x95, 0xC0, 0x41, 0xBC, 0x01, 0x00, 0x00, 0x00, 0x84, 0xC0, 0x0F, 0x85,
    0x2F, 0xF9, 0xFF, 0xFF, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x3B, 0x83, 0xB8, 0x00, 0x00, 0x00, 0x0F,
    0x84, 0x38, 0xF9, 0xFF, 0xFF, 0x48, 0x8D, 0x50, 0x01, 0x48, 0x89, 0x53, 0x08, 0x0F, 0xB6, 0x00,
    0x83, 0xF8, 0x39, 0x0F, 0x8E, 0x31, 0xF9, 0xFF, 0xFF, 0x83, 0xE8, 0x41, 0x83, 0xF8, 0x39, 0x0F,
    0x87, 0x33, 0xF9, 0xFF, 0xFF, 0x48, 0xBA, 0xFF, 0xFF, 0xFF, 0x43, 0xFF, 0xFF, 0xFF, 0x03, 0x48,
    0x0F, 0xA3, 0xC2, 0x0F, 0x83, 0x1F, 0xF9, 0xFF, 0xFF, 0x49, 0x83, 0xC4, 0x01, 0xEB, 0xB5, 0x85,
    0xED, 0x74, 0x12, 0xBA, 0x07, 0x00, 0x00, 0x00, 0xE9, 0x4F, 0xF8, 0xFF, 0xFF, 0x85, 0xED, 0x0F,
    0x85, 0x42, 0xF8, 0xFF, 0xFF, 0x48, 0x83, 0xBB, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x05, 0x48,
    0x83, 0x6B, 0x08, 0x01, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x00, 0x16, 0x00, 0x00, 0x00, 0x31,
    0xF6, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xD9, 0xEE, 0xE9, 0x7F, 0xF7, 0xFF, 0xFF,
    0x85, 0xED, 0x74, 0xD1, 0xBA, 0x05, 0x00, 0x00, 0x00, 0xE9, 0x0E, 0xF8, 0xFF, 0xFF, 0x85, 0xED,
    0x74, 0xC3, 0xBA, 0x06, 0x00, 0x00, 0x00, 0xE9, 0x00, 0xF8, 0xFF, 0xFF, 0x48, 0x83, 0xBB, 0xC0,
    0x00, 0x00, 0x00, 0x00, 0x0F, 0x88, 0x3C, 0xF7, 0xFF, 0xFF, 0x48, 0x83, 0x6B, 0x08, 0x01, 0xE9,
    0x32, 0xF7, 0xFF, 0xFF, 0xD9, 0xEE]

noncomputable def instrs0 : List (Nat × Nat) :=
  [(0x0, 3), (0x3, 6), (0x9, 2), (0xb, 2), (0xd, 7), (0x14, 2), (0x16, 2), (0x18, 2), (0x1a, 1),
    (0x1b, 2), (0x1d, 1), (0x1e, 3), (0x21, 4), (0x25, 4), (0x29, 7), (0x30, 4), (0x34, 11),
    (0x3f, 1), (0x40, 4), (0x44, 7), (0x4b, 6), (0x51, 4), (0x55, 4), (0x59, 3), (0x5c, 3),
    (0x5f, 3), (0x62, 2), (0x64, 3), (0x67, 2), (0x69, 3), (0x6c, 6), (0x72, 3), (0x75, 2),
    (0x77, 2), (0x79, 3), (0x7c, 3), (0x7f, 2), (0x81, 3), (0x84, 4), (0x88, 7), (0x8f, 6),
    (0x95, 4), (0x99, 4), (0x9d, 3), (0xa0, 2), (0xa2, 3), (0xa5, 3), (0xa8, 6), (0xae, 4),
    (0xb2, 7), (0xb9, 6), (0xbf, 4), (0xc3, 4), (0xc7, 3), (0xca, 3), (0xcd, 3), (0xd0, 6),
    (0xd6, 4), (0xda, 7), (0xe1, 6), (0xe7, 4), (0xeb, 4), (0xef, 3), (0xf2, 3), (0xf5, 3),
    (0xf8, 6), (0xfe, 4), (0x102, 7), (0x109, 6), (0x10f, 4), (0x113, 4), (0x117, 3), (0x11a, 3),
    (0x11d, 3), (0x120, 6), (0x126, 4), (0x12a, 7), (0x131, 6), (0x137, 4), (0x13b, 4), (0x13f, 3),
    (0x142, 3), (0x145, 3), (0x148, 6), (0x14e, 4), (0x152, 7), (0x159, 6), (0x15f, 4), (0x163, 4),
    (0x167, 3), (0x16a, 3), (0x16d, 3), (0x170, 6), (0x176, 4), (0x17a, 7), (0x181, 6), (0x187, 4),
    (0x18b, 4), (0x18f, 3), (0x192, 3), (0x195, 3), (0x198, 6), (0x19e, 4), (0x1a2, 7), (0x1a9, 6),
    (0x1af, 4), (0x1b3, 4), (0x1b7, 3), (0x1ba, 3), (0x1bd, 3), (0x1c0, 6), (0x1c6, 4), (0x1ca, 5),
    (0x1cf, 8), (0x1d7, 5), (0x1dc, 3), (0x1df, 4), (0x1e3, 1), (0x1e4, 1), (0x1e5, 2), (0x1e7, 2),
    (0x1e9, 2), (0x1eb, 2), (0x1ed, 1), (0x1ee, 3), (0x1f1, 5), (0x1f6, 2), (0x1f8, 3), (0x1fb, 3),
    (0x1fe, 6), (0x204, 5), (0x209, 3), (0x20c, 5), (0x211, 2), (0x213, 5), (0x218, 3), (0x21b, 5),
    (0x220, 2), (0x222, 5), (0x227, 3), (0x22a, 5), (0x22f, 2), (0x231, 5), (0x236, 3), (0x239, 5),
    (0x23e, 5), (0x243, 3), (0x246, 5), (0x24b, 5), (0x250, 3), (0x253, 5), (0x258, 5), (0x25d, 3),
    (0x260, 5), (0x265, 5), (0x26a, 3), (0x26d, 5), (0x272, 5), (0x277, 5), (0x27c, 8), (0x284, 6),
    (0x28a, 5), (0x28f, 4), (0x293, 4), (0x297, 2), (0x299, 4), (0x29d, 4), (0x2a1, 2), (0x2a3, 4),
    (0x2a7, 4), (0x2ab, 4), (0x2af, 4), (0x2b3, 4), (0x2b7, 5), (0x2bc, 4), (0x2c0, 4), (0x2c4, 5),
    (0x2c9, 4), (0x2cd, 4), (0x2d1, 5), (0x2d6, 3), (0x2d9, 5), (0x2de, 5), (0x2e3, 3), (0x2e6, 5),
    (0x2eb, 5), (0x2f0, 3), (0x2f3, 5), (0x2f8, 3), (0x2fb, 3), (0x2fe, 5), (0x303, 8), (0x30b, 2),
    (0x30d, 5), (0x312, 6), (0x31d, 3), (0x320, 5), (0x325, 5), (0x32a, 3), (0x32d, 6), (0x333, 3),
    (0x336, 2), (0x338, 8), (0x340, 2), (0x342, 5), (0x347, 2), (0x349, 6), (0x34f, 4), (0x353, 2),
    (0x355, 5), (0x35a, 4), (0x35e, 2), (0x360, 2), (0x362, 2), (0x364, 5), (0x380, 5), (0x385, 4),
    (0x389, 5), (0x38e, 3), (0x391, 2), (0x393, 5), (0x398, 3), (0x39b, 3), (0x39e, 5), (0x3a3, 3),
    (0x3a6, 5), (0x3ab, 4), (0x3af, 7), (0x3b6, 2), (0x3b8, 4), (0x3bc, 4), (0x3c0, 3), (0x3c3, 2),
    (0x3c5, 2), (0x3c7, 3), (0x3ca, 5), (0x3cf, 2), (0x3d1, 3), (0x3d4, 5), (0x3d9, 5), (0x3de, 3),
    (0x3e1, 2), (0x3e3, 4), (0x3e7, 7), (0x3ee, 2), (0x3f0, 4), (0x3f4, 4), (0x3f8, 3), (0x3fb, 2),
    (0x3fd, 3), (0x400, 3), (0x403, 3), (0x406, 2), (0x408, 2), (0x41e, 4), (0x422, 7), (0x429, 2),
    (0x42b, 4), (0x42f, 4), (0x433, 3), (0x436, 3), (0x439, 2), (0x43b, 3), (0x43e, 3), (0x441, 5),
    (0x446, 3), (0x449, 2), (0x44b, 3), (0x44e, 4), (0x452, 5), (0x457, 4), (0x45b, 4), (0x45f, 5),
    (0x464, 3), (0x467, 2), (0x469, 4), (0x46d, 7), (0x474, 2), (0x476, 4), (0x47a, 4), (0x47e, 3),
    (0x481, 2), (0x483, 6), (0x489, 5), (0x48e, 3), (0x491, 2), (0x493, 3), (0x496, 3), (0x499, 3),
    (0x49c, 4), (0x4a0, 2), (0x4a2, 4), (0x4a6, 4), (0x4aa, 4), (0x4ae, 5), (0x4b3, 4), (0x4b7, 7),
    (0x4be, 2), (0x4c0, 4), (0x4c4, 4), (0x4c8, 3), (0x4cb, 3), (0x4ce, 3), (0x4d1, 2), (0x4d3, 2),
    (0x4d5, 3), (0x4d8, 4), (0x4dc, 4), (0x4e0, 2), (0x4e2, 3), (0x4e5, 6), (0x4eb, 3), (0x4ee, 6),
    (0x4f4, 3), (0x4f7, 6), (0x4fd, 2), (0x4ff, 4), (0x503, 2), (0x505, 2), (0x51b, 2), (0x51d, 2),
    (0x51f, 4), (0x523, 2), (0x525, 2), (0x527, 6), (0x53e, 4), (0x560, 4), (0x564, 4), (0x57f, 2),
    (0x585, 3), (0x588, 4), (0x58c, 4), (0x590, 6), (0x596, 4), (0x59a, 4), (0x59e, 4), (0x5a2, 6),
    (0x5a8, 5), (0x5ad, 2), (0x5b9, 5), (0x5be, 4), (0x5c2, 2), (0x5c4, 3), (0x5c7, 6), (0x5cd, 4),
    (0x5d1, 4), (0x5d5, 2), (0x5d7, 5), (0x5dc, 2), (0x5de, 2), (0x5e0, 4), (0x5e4, 4), (0x5e8, 2),
    (0x5ea, 3), (0x5ed, 5), (0x5f2, 2), (0x5f4, 2), (0x5f6, 4), (0x5fa, 4), (0x5fe, 5), (0x603, 4),
    (0x607, 5), (0x60c, 3), (0x60f, 5), (0x614, 4), (0x618, 5), (0x61d, 4), (0x621, 5), (0x626, 4),
    (0x62a, 5), (0x62f, 4), (0x633, 5), (0x638, 4), (0x63c, 5), (0x641, 2), (0x643, 3), (0x646, 5),
    (0x64b, 3), (0x653, 5), (0x658, 5), (0x65d, 3), (0x66d, 5), (0x672, 6), (0x678, 2), (0x67f, 2),
    (0x686, 4), (0x68a, 3), (0x6a2, 2), (0x6a9, 4), (0x6ad, 3), (0x6c5, 2), (0x6c9, 2), (0x6cf, 3),
    (0x6d2, 2), (0x6d4, 6), (0x6e5, 2), (0x6f3, 2), (0x707, 3), (0x70a, 3), (0x70d, 4), (0x711, 6),
    (0x717, 4), (0x71b, 6), (0x721, 4), (0x745, 4), (0x763, 4), (0x767, 4), (0x76b, 4), (0x775, 2),
    (0x78a, 4), (0x78e, 2), (0x790, 2), (0x79c, 3), (0x79f, 2), (0x7a1, 2), (0x7ac, 2), (0x7b2, 2),
    (0x7ba, 2), (0x7c0, 2), (0x7de, 2), (0x7e0, 3), (0x7e8, 3), (0x7f1, 4), (0x7f5, 2), (0x7f7, 3),
    (0x7ff, 1), (0x800, 1), (0x801, 5), (0x806, 2), (0x810, 4), (0x814, 2), (0x816, 4), (0x81a, 4),
    (0x81e, 5), (0x823, 4), (0x827, 2), (0x829, 4), (0x82d, 6), (0x833, 4), (0x837, 6), (0x83d, 4),
    (0x841, 6), (0x847, 4), (0x84b, 6), (0x851, 4), (0x855, 4), (0x859, 6), (0x85f, 3), (0x862, 2),
    (0x864, 4), (0x868, 4), (0x86c, 4), (0x870, 3), (0x873, 3), (0x876, 6), (0x87c, 8), (0x884, 2),
    (0x886, 5), (0x88b, 2), (0x88d, 3), (0x890, 6), (0x896, 5), (0x89b, 3), (0x89e, 2), (0x8a0, 2),
    (0x8a2, 3), (0x8a5, 6), (0x8ab, 4), (0x8af, 2), (0x8b1, 3), (0x8b4, 6), (0x8ba, 2), (0x8c1, 2),
    (0x8d1, 5), (0x8d6, 4), (0x8da, 6), (0x8e0, 4), (0x8e4, 4), (0x8e8, 5), (0x8ed, 3), (0x8f0, 2),
    (0x8f2, 4), (0x8f6, 7), (0x8fd, 6), (0x903, 4), (0x907, 4), (0x90b, 3), (0x90e, 3), (0x911, 3),
    (0x914, 6), (0x91a, 8), (0x922, 2), (0x924, 5), (0x929, 4), (0x92d, 3), (0x930, 3), (0x933, 3),
    (0x936, 3), (0x939, 3), (0x93c, 1), (0x93d, 1), (0x93e, 2), (0x940, 2), (0x942, 2), (0x944, 2),
    (0x946, 5), (0x94b, 2), (0x94d, 5), (0x952, 3), (0x955, 2), (0x957, 4), (0x95b, 7)]

noncomputable def instrs1 : List (Nat × Nat) :=
  [(0x962, 6), (0x968, 4), (0x96c, 4), (0x970, 3), (0x973, 3), (0x976, 3), (0x979, 6), (0x97f, 4),
    (0x983, 7), (0x98a, 6), (0x990, 4), (0x994, 4), (0x998, 3), (0x99b, 3), (0x99e, 3), (0x9a1, 6),
    (0x9a7, 4), (0x9ab, 7), (0x9b2, 6), (0x9b8, 4), (0x9bc, 4), (0x9c0, 3), (0x9c3, 3), (0x9c6, 6),
    (0x9cc, 2), (0x9ce, 6), (0x9d4, 4), (0x9d8, 7), (0x9df, 6), (0x9e5, 4), (0x9e9, 4), (0x9ed, 3),
    (0x9f0, 3), (0x9f3, 6), (0x9f9, 3), (0x9fc, 3), (0x9ff, 6), (0xa05, 10), (0xa0f, 4), (0xa13, 6),
    (0xa19, 4), (0xa1d, 2), (0xa1f, 2), (0xa21, 2), (0xa23, 5), (0xa28, 5), (0xa2d, 2), (0xa2f, 6),
    (0xa35, 8), (0xa3d, 2), (0xa3f, 5), (0xa44, 5), (0xa49, 6), (0xa4f, 2), (0xa51, 3), (0xa54, 5),
    (0xa59, 2), (0xa60, 2), (0xa62, 2), (0xa64, 5), (0xa69, 5), (0xa6e, 2), (0xa70, 2), (0xa72, 5),
    (0xa77, 5), (0xa7c, 8), (0xa84, 6), (0xa8a, 5), (0xa8f, 5), (0xa94, 2)]

noncomputable def offsets0 : NatTable :=
  (.node 0x3 (.node 0xb (.node 0x18 (.node 0x30 (.node 0x72 (.node 0xf2 (.node 0x1f8 (.node 0x422
    (.node 0x95b .nil .nil) .nil) (.node 0x678 .nil .nil)) (.node 0x303 (.node 0x51b
    (.node 0xa72 .nil .nil) .nil) (.node 0x85f .nil .nil))) (.node 0x181 (.node 0x27c (.node 0x496
    (.node 0x9ed .nil .nil) .nil) (.node 0x7ac .nil .nil)) (.node 0x39e (.node 0x5e4 .nil .nil)
    (.node 0x8ed .nil .nil)))) (.node 0xa8 (.node 0x13b (.node 0x236 (.node 0x45b
    (.node 0x9a1 .nil .nil) .nil) (.node 0x70d .nil .nil)) (.node 0x34f (.node 0x59e .nil .nil)
    (.node 0x89e .nil .nil))) (.node 0x1c6 (.node 0x2c0 (.node 0x4d1 (.node 0xa2f .nil .nil) .nil)
    (.node 0x816 .nil .nil)) (.node 0x3d9 (.node 0x621 .nil .nil) (.node 0x930 .nil .nil)))))
    (.node 0x59 (.node 0x88 (.node 0x117 (.node 0x218 (.node 0x43e (.node 0x97f .nil .nil) .nil)
    (.node 0x6c9 .nil .nil)) (.node 0x32d (.node 0x564 .nil .nil) (.node 0x87c .nil .nil)))
    (.node 0x1a2 (.node 0x2a1 (.node 0x4b3 (.node 0xa13 .nil .nil) .nil) (.node 0x7f5 .nil .nil))
    (.node 0x3c0 (.node 0x5fe .nil .nil) (.node 0x90e .nil .nil)))) (.node 0xcd (.node 0x15f
    (.node 0x258 (.node 0x47a (.node 0x9c6 .nil .nil) .nil) (.node 0x76b .nil .nil)) (.node 0x380
    (.node 0x5c7 .nil .nil) (.node 0x8ba .nil .nil))) (.node 0x1e5 (.node 0x2e3 (.node 0x4eb
    (.node 0xa54 .nil .nil) .nil) (.node 0x837 .nil .nil)) (.node 0x3f8 (.node 0x643 .nil .nil)
    (.node 0x942 .nil .nil)))))) (.node 0x1e (.node 0x44 (.node 0x7c (.node 0x102 (.node 0x209
    (.node 0x433 (.node 0x970 .nil .nil) .nil) (.node 0x6a2 .nil .nil)) (.node 0x31d (.node 0x525
    (.node 0xa8a .nil .nil) .nil) (.node 0x86c .nil .nil))) (.node 0x192 (.node 0x293 (.node 0x4a2
    (.node 0x9fc .nil .nil) .nil) (.node 0x7de .nil .nil)) (.node 0x3af (.node 0x5f2 .nil .nil)
    (.node 0x8fd .nil .nil)))) (.node 0xbf (.node 0x148 (.node 0x246 (.node 0x469
    (.node 0x9b8 .nil .nil) .nil) (.node 0x721 .nil .nil)) (.node 0x35e (.node 0x5b9 .nil .nil)
    (.node 0x8ab .nil .nil))) (.node 0x1dc (.node 0x2d1 (.node 0x4dc (.node 0xa44 .nil .nil) .nil)
    (.node 0x827 .nil .nil)) (.node 0x3e7 (.node 0x633 .nil .nil) (.node 0x93c .nil .nil)))))
    (.node 0x64 (.node 0x9d (.node 0x126 (.node 0x227 (.node 0x44b (.node 0x994 .nil .nil) .nil)
    (.node 0x6e5 .nil .nil)) (.node 0x340 (.node 0x58c .nil .nil) (.node 0x88d .nil .nil)))
    (.node 0x1b7 (.node 0x2af (.node 0x4c4 (.node 0xa21 .nil .nil) .nil) (.node 0x801 .nil .nil))
    (.node 0x3ca (.node 0x60f .nil .nil) (.node 0x922 .nil .nil)))) (.node 0xe1 (.node 0x16d
    (.node 0x26a (.node 0x489 (.node 0x9d8 .nil .nil) .nil) (.node 0x790 .nil .nil)) (.node 0x391
    (.node 0x5d7 .nil .nil) (.node 0x8da .nil .nil))) (.node 0x1ed (.node 0x2f3 (.node 0x4fd
    (.node 0xa64 .nil .nil) .nil) (.node 0x84b .nil .nil)) (.node 0x403 (.node 0x658 .nil .nil)
    (.node 0x94d .nil .nil))))))) (.node 0x14 (.node 0x1b (.node 0x3f (.node 0x77 (.node 0xf8
    (.node 0x1fe (.node 0x42b (.node 0x968 .nil .nil) .nil) (.node 0x686 .nil .nil)) (.node 0x30d
    (.node 0x51f (.node 0xa7c .nil .nil) .nil) (.node 0x864 .nil .nil))) (.node 0x18b (.node 0x28a
    (.node 0x49c (.node 0x9f3 .nil .nil) .nil) (.node 0x7ba .nil .nil)) (.node 0x3a6
    (.node 0x5ea .nil .nil) (.node 0x8f2 .nil .nil)))) (.node 0xb2 (.node 0x142 (.node 0x23e
    (.node 0x464 (.node 0x9ab .nil .nil) .nil) (.node 0x717 .nil .nil)) (.node 0x355
    (.node 0x5a8 .nil .nil) (.node 0x8a2 .nil .nil))) (.node 0x1cf (.node 0x2c9 (.node 0x4d5
    (.node 0xa3d .nil .nil) .nil) (.node 0x81e .nil .nil)) (.node 0x3e1 (.node 0x62a .nil .nil)
    (.node 0x936 .nil .nil))))) (.node 0x5f (.node 0x95 (.node 0x11d (.node 0x220 (.node 0x446
    (.node 0x98a .nil .nil) .nil) (.node 0x6d2 .nil .nil)) (.node 0x336 (.node 0x585 .nil .nil)
    (.node 0x886 .nil .nil))) (.node 0x1af (.node 0x2a7 (.node 0x4be (.node 0xa1d .nil .nil) .nil)
    (.node 0x7ff .nil .nil)) (.node 0x3c5 (.node 0x607 .nil .nil) (.node 0x914 .nil .nil))))
    (.node 0xd6 (.node 0x167 (.node 0x260 (.node 0x481 (.node 0x9ce .nil .nil) .nil)
    (.node 0x78a .nil .nil)) (.node 0x389 (.node 0x5d1 .nil .nil) (.node 0x8d1 .nil .nil)))
    (.node 0x1e9 (.node 0x2eb (.node 0x4f4 (.node 0xa60 .nil .nil) .nil) (.node 0x841 .nil .nil))
    (.node 0x3fd (.node 0x64b .nil .nil) (.node 0x946 .nil .nil)))))) (.node 0x25 (.node 0x51
    (.node 0x81 (.node 0x10f (.node 0x211 (.node 0x439 (.node 0x976 .nil .nil) .nil)
    (.node 0x6ad .nil .nil)) (.node 0x325 (.node 0x53e (.node 0xa94 .nil .nil) .nil)
    (.node 0x873 .nil .nil))) (.node 0x198 (.node 0x299 (.node 0x4aa (.node 0xa05 .nil .nil) .nil)
    (.node 0x7e8 .nil .nil)) (.node 0x3b8 (.node 0x5f6 .nil .nil) (.node 0x907 .nil .nil))))
    (.node 0xc7 (.node 0x152 (.node 0x250 (.node 0x474 (.node 0x9c0 .nil .nil) .nil)
    (.node 0x763 .nil .nil)) (.node 0x362 (.node 0x5c2 .nil .nil) (.node 0x8b1 .nil .nil)))
    (.node 0x1e3 (.node 0x2d9 (.node 0x4e2 (.node 0xa4f .nil .nil) .nil) (.node 0x82d .nil .nil))
    (.node 0x3f0 (.node 0x63c .nil .nil) (.node 0x93e .nil .nil))))) (.node 0x69 (.node 0xa2
    (.node 0x131 (.node 0x22f (.node 0x452 (.node 0x99b .nil .nil) .nil) (.node 0x707 .nil .nil))
    (.node 0x347 (.node 0x596 .nil .nil) (.node 0x896 .nil .nil))) (.node 0x1bd (.node 0x2b7
    (.node 0x4cb (.node 0xa28 .nil .nil) .nil) (.node 0x810 .nil .nil)) (.node 0x3d1
    (.node 0x618 .nil .nil) (.node 0x929 .nil .nil)))) (.node 0xeb (.node 0x176 (.node 0x272
    (.node 0x491 (.node 0x9e5 .nil .nil) .nil) (.node 0x79f .nil .nil)) (.node 0x398
    (.node 0x5de .nil .nil) (.node 0x8e4 .nil .nil))) (.node 0x1f1 (.node 0x2fb (.node 0x503
    (.node 0xa6e .nil .nil) .nil) (.node 0x855 .nil .nil)) (.node 0x408 (.node 0x66d .nil .nil)
    (.node 0x955 .nil .nil))))))))

noncomputable def offsets1 : NatTable :=
  (.node 0x9 (.node 0xd (.node 0x1a (.node 0x34 (.node 0x75 (.node 0xf5 (.node 0x1fb (.node 0x429
    (.node 0x962 .nil .nil) .nil) (.node 0x67f .nil .nil)) (.node 0x30b (.node 0x51d
    (.node 0xa77 .nil .nil) .nil) (.node 0x862 .nil .nil))) (.node 0x187 (.node 0x284 (.node 0x499
    (.node 0x9f0 .nil .nil) .nil) (.node 0x7b2 .nil .nil)) (.node 0x3a3 (.node 0x5e8 .nil .nil)
    (.node 0x8f0 .nil .nil)))) (.node 0xae (.node 0x13f (.node 0x239 (.node 0x45f
    (.node 0x9a7 .nil .nil) .nil) (.node 0x711 .nil .nil)) (.node 0x353 (.node 0x5a2 .nil .nil)
    (.node 0x8a0 .nil .nil))) (.node 0x1ca (.node 0x2c4 (.node 0x4d3 (.node 0xa35 .nil .nil) .nil)
    (.node 0x81a .nil .nil)) (.node 0x3de (.node 0x626 .nil .nil) (.node 0x933 .nil .nil)))))
    (.node 0x5c (.node 0x8f (.node 0x11a (.node 0x21b (.node 0x441 (.node 0x983 .nil .nil) .nil)
    (.node 0x6cf .nil .nil)) (.node 0x333 (.node 0x57f .nil .nil) (.node 0x884 .nil .nil)))
    (.node 0x1a9 (.node 0x2a3 (.node 0x4b7 (.node 0xa19 .nil .nil) .nil) (.node 0x7f7 .nil .nil))
    (.node 0x3c3 (.node 0x603 .nil .nil) (.node 0x911 .nil .nil)))) (.node 0xd0 (.node 0x163
    (.node 0x25d (.node 0x47e (.node 0x9cc .nil .nil) .nil) (.node 0x775 .nil .nil)) (.node 0x385
    (.node 0x5cd .nil .nil) (.node 0x8c1 .nil .nil))) (.node 0x1e7 (.node 0x2e6 (.node 0x4ee
    (.node 0xa59 .nil .nil) .nil) (.node 0x83d .nil .nil)) (.node 0x3fb (.node 0x646 .nil .nil)
    (.node 0x944 .nil .nil)))))) (.node 0x21 (.node 0x4b (.node 0x7f (.node 0x109 (.node 0x20c
    (.node 0x436 (.node 0x973 .nil .nil) .nil) (.node 0x6a9 .nil .nil)) (.node 0x320 (.node 0x527
    (.node 0xa8f .nil .nil) .nil) (.node 0x870 .nil .nil))) (.node 0x195 (.node 0x297 (.node 0x4a6
    (.node 0x9ff .nil .nil) .nil) (.node 0x7e0 .nil .nil)) (.node 0x3b6 (.node 0x5f4 .nil .nil)
    (.node 0x903 .nil .nil)))) (.node 0xc3 (.node 0x14e (.node 0x24b (.node 0x46d
    (.node 0x9bc .nil .nil) .nil) (.node 0x745 .nil .nil)) (.node 0x360 (.node 0x5be .nil .nil)
    (.node 0x8af .nil .nil))) (.node 0x1df (.node 0x2d6 (.node 0x4e0 (.node 0xa49 .nil .nil) .nil)
    (.node 0x829 .nil .nil)) (.node 0x3ee (.node 0x638 .nil .nil) (.node 0x93d .nil .nil)))))
    (.node 0x67 (.node 0xa0 (.node 0x12a (.node 0x22a (.node 0x44e (.node 0x998 .nil .nil) .nil)
    (.node 0x6f3 .nil .nil)) (.node 0x342 (.node 0x590 .nil .nil) (.node 0x890 .nil .nil)))
    (.node 0x1ba (.node 0x2b3 (.node 0x4c8 (.node 0xa23 .nil .nil) .nil) (.node 0x806 .nil .nil))
    (.node 0x3cf (.node 0x614 .nil .nil) (.node 0x924 .nil .nil)))) (.node 0xe7 (.node 0x170
    (.node 0x26d (.node 0x48e (.node 0x9df .nil .nil) .nil) (.node 0x79c .nil .nil)) (.node 0x393
    (.node 0x5dc .nil .nil) (.node 0x8e0 .nil .nil))) (.node 0x1ee (.node 0x2f8 (.node 0x4ff
    (.node 0xa69 .nil .nil) .nil) (.node 0x851 .nil .nil)) (.node 0x406 (.node 0x65d .nil .nil)
    (.node 0x952 .nil .nil))))))) (.node 0x16 (.node 0x1d (.node 0x40 (.node 0x79 (.node 0xfe
    (.node 0x204 (.node 0x42f (.node 0x96c .nil .nil) .nil) (.node 0x68a .nil .nil)) (.node 0x312
    (.node 0x523 (.node 0xa84 .nil .nil) .nil) (.node 0x868 .nil .nil))) (.node 0x18f (.node 0x28f
    (.node 0x4a0 (.node 0x9f9 .nil .nil) .nil) (.node 0x7c0 .nil .nil)) (.node 0x3ab
    (.node 0x5ed .nil .nil) (.node 0x8f6 .nil .nil)))) (.node 0xb9 (.node 0x145 (.node 0x243
    (.node 0x467 (.node 0x9b2 .nil .nil) .nil) (.node 0x71b .nil .nil)) (.node 0x35a
    (.node 0x5ad .nil .nil) (.node 0x8a5 .nil .nil))) (.node 0x1d7 (.node 0x2cd (.node 0x4d8
    (.node 0xa3f .nil .nil) .nil) (.node 0x823 .nil .nil)) (.node 0x3e3 (.node 0x62f .nil .nil)
    (.node 0x939 .nil .nil))))) (.node 0x62 (.node 0x99 (.node 0x120 (.node 0x222 (.node 0x449
    (.node 0x990 .nil .nil) .nil) (.node 0x6d4 .nil .nil)) (.node 0x338 (.node 0x588 .nil .nil)
    (.node 0x88b .nil .nil))) (.node 0x1b3 (.node 0x2ab (.node 0x4c0 (.node 0xa1f .nil .nil) .nil)
    (.node 0x800 .nil .nil)) (.node 0x3c7 (.node 0x60c .nil .nil) (.node 0x91a .nil .nil))))
    (.node 0xda (.node 0x16a (.node 0x265 (.node 0x483 (.node 0x9d4 .nil .nil) .nil)
    (.node 0x78e .nil .nil)) (.node 0x38e (.node 0x5d5 .nil .nil) (.node 0x8d6 .nil .nil)))
    (.node 0x1eb (.node 0x2f0 (.node 0x4f7 (.node 0xa62 .nil .nil) .nil) (.node 0x847 .nil .nil))
    (.node 0x400 (.node 0x653 .nil .nil) (.node 0x94b .nil .nil)))))) (.node 0x29 (.node 0x55
    (.node 0x84 (.node 0x113 (.node 0x213 (.node 0x43b (.node 0x979 .nil .nil) .nil)
    (.node 0x6c5 .nil .nil)) (.node 0x32a (.node 0x560 .nil .nil) (.node 0x876 .nil .nil)))
    (.node 0x19e (.node 0x29d (.node 0x4ae (.node 0xa0f .nil .nil) .nil) (.node 0x7f1 .nil .nil))
    (.node 0x3bc (.node 0x5fa .nil .nil) (.node 0x90b .nil .nil)))) (.node 0xca (.node 0x159
    (.node 0x253 (.node 0x476 (.node 0x9c3 .nil .nil) .nil) (.node 0x767 .nil .nil)) (.node 0x364
    (.node 0x5c4 .nil .nil) (.node 0x8b4 .nil .nil))) (.node 0x1e4 (.node 0x2de (.node 0x4e5
    (.node 0xa51 .nil .nil) .nil) (.node 0x833 .nil .nil)) (.node 0x3f4 (.node 0x641 .nil .nil)
    (.node 0x940 .nil .nil))))) (.node 0x6c (.node 0xa5 (.node 0x137 (.node 0x231 (.node 0x457
    (.node 0x99e .nil .nil) .nil) (.node 0x70a .nil .nil)) (.node 0x349 (.node 0x59a .nil .nil)
    (.node 0x89b .nil .nil))) (.node 0x1c0 (.node 0x2bc (.node 0x4ce (.node 0xa2d .nil .nil) .nil)
    (.node 0x814 .nil .nil)) (.node 0x3d4 (.node 0x61d .nil .nil) (.node 0x92d .nil .nil))))
    (.node 0xef (.node 0x17a (.node 0x277 (.node 0x493 (.node 0x9e9 .nil .nil) .nil)
    (.node 0x7a1 .nil .nil)) (.node 0x39b (.node 0x5e0 .nil .nil) (.node 0x8e8 .nil .nil)))
    (.node 0x1f6 (.node 0x2fe (.node 0x505 (.node 0xa70 .nil .nil) .nil) (.node 0x859 .nil .nil))
    (.node 0x41e (.node 0x672 .nil .nil) (.node 0x957 .nil .nil))))))))

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1, bytes2].flatten
  instrs := instrs0 ++ instrs1
  relocs := [⟨0x10, .pc32, "CSWTCH.38", (-4)⟩, ⟨0x2c, .pc32, "CSWTCH.39", (-4)⟩,
    ⟨0x1d3, .pc32, ".rodata", 1928⟩, ⟨0x1f2, .plt32, "__shgetc", (-4)⟩,
    ⟨0x20d, .plt32, "__shgetc", (-4)⟩, ⟨0x21c, .plt32, "__shgetc", (-4)⟩,
    ⟨0x22b, .plt32, "__shgetc", (-4)⟩, ⟨0x23a, .plt32, "__shgetc", (-4)⟩,
    ⟨0x247, .plt32, "__shgetc", (-4)⟩, ⟨0x254, .plt32, "__shgetc", (-4)⟩,
    ⟨0x261, .plt32, "__shgetc", (-4)⟩, ⟨0x26e, .plt32, "__shgetc", (-4)⟩,
    ⟨0x2da, .plt32, "__shgetc", (-4)⟩, ⟨0x2e7, .plt32, "__shgetc", (-4)⟩,
    ⟨0x2f4, .plt32, "__shgetc", (-4)⟩, ⟨0x314, .pc32, ".rodata", 1924⟩,
    ⟨0x321, .plt32, "__shgetc", (-4)⟩, ⟨0x39f, .plt32, "__shgetc", (-4)⟩,
    ⟨0x3cb, .plt32, "__shgetc", (-4)⟩, ⟨0x3d5, .plt32, "__shgetc", (-4)⟩,
    ⟨0x442, .plt32, "__shgetc", (-4)⟩, ⟨0x453, .plt32, "__shgetc", (-4)⟩,
    ⟨0x529, .pc32, ".rodata", 1888⟩, ⟨0x5ee, .plt32, "__shlim", (-4)⟩,
    ⟨0x6d6, .pc32, ".rodata", 1888⟩, ⟨0x947, .plt32, "decfloat", (-4)⟩,
    ⟨0xa45, .plt32, "__errno_location", (-4)⟩, ⟨0xa55, .plt32, "__shlim", (-4)⟩]
  links := []
  offsets := (.node 0x0 offsets0 offsets1)
  firsts := (.node 0x0 (.node 0x2 (.node 0x15 (.node 0x29 (.node 0x42 (.node 0x74 (.node 0xbc
    (.node 0x14d .nil .nil) (.node 0x1cb .nil .nil)) (.node 0x101 (.node 0x18d .nil .nil)
    (.node 0x22e .nil .nil))) (.node 0x98 (.node 0xdc (.node 0x172 .nil .nil)
    (.node 0x201 .nil .nil)) (.node 0x127 (.node 0x1a5 .nil .nil) .nil))) (.node 0x5a (.node 0x8b
    (.node 0xca (.node 0x15e .nil .nil) (.node 0x1e1 .nil .nil)) (.node 0x113
    (.node 0x19c .nil .nil) (.node 0x23b .nil .nil))) (.node 0xa8 (.node 0xed
    (.node 0x183 .nil .nil) (.node 0x21a .nil .nil)) (.node 0x13e (.node 0x1b8 .nil .nil) .nil))))
    (.node 0x36 (.node 0x4e (.node 0x83 (.node 0xc3 (.node 0x156 .nil .nil)
    (.node 0x1d8 .nil .nil)) (.node 0x10b (.node 0x195 .nil .nil) (.node 0x234 .nil .nil)))
    (.node 0x9e (.node 0xe5 (.node 0x17d .nil .nil) (.node 0x20d .nil .nil)) (.node 0x135
    (.node 0x1ad .nil .nil) .nil))) (.node 0x66 (.node 0x92 (.node 0xd4 (.node 0x165 .nil .nil)
    (.node 0x1ec .nil .nil)) (.node 0x11e (.node 0x1a1 .nil .nil) (.node 0x243 .nil .nil)))
    (.node 0xb6 (.node 0xf5 (.node 0x188 .nil .nil) (.node 0x225 .nil .nil)) (.node 0x145
    (.node 0x1c5 .nil .nil) .nil))))) (.node 0x1d (.node 0x30 (.node 0x48 (.node 0x7e (.node 0xc1
    (.node 0x152 .nil .nil) (.node 0x1d3 .nil .nil)) (.node 0x106 (.node 0x193 .nil .nil)
    (.node 0x232 .nil .nil))) (.node 0x9b (.node 0xe0 (.node 0x176 .nil .nil)
    (.node 0x207 .nil .nil)) (.node 0x12d (.node 0x1a9 .nil .nil) .nil))) (.node 0x60 (.node 0x8f
    (.node 0xcf (.node 0x163 .nil .nil) (.node 0x1e7 .nil .nil)) (.node 0x11a
    (.node 0x19f .nil .nil) (.node 0x23f .nil .nil))) (.node 0xb1 (.node 0xf0
    (.node 0x186 .nil .nil) (.node 0x220 .nil .nil)) (.node 0x141 (.node 0x1bc .nil .nil) .nil))))
    (.node 0x3c (.node 0x54 (.node 0x87 (.node 0xc6 (.node 0x15b .nil .nil)
    (.node 0x1dc .nil .nil)) (.node 0x10f (.node 0x199 .nil .nil) (.node 0x238 .nil .nil)))
    (.node 0xa1 (.node 0xea (.node 0x180 .nil .nil) (.node 0x213 .nil .nil)) (.node 0x139
    (.node 0x1b4 .nil .nil) .nil))) (.node 0x6c (.node 0x95 (.node 0xd7 (.node 0x16e .nil .nil)
    (.node 0x1fa .nil .nil)) (.node 0x123 (.node 0x1a3 .nil .nil) .nil)) (.node 0xb9 (.node 0xfd
    (.node 0x18b .nil .nil) (.node 0x22a .nil .nil)) (.node 0x148
    (.node 0x1c9 .nil .nil) .nil)))))) (.node 0x12 (.node 0x1b (.node 0x2c (.node 0x45 (.node 0x7c
    (.node 0xbf (.node 0x151 .nil .nil) (.node 0x1cd .nil .nil)) (.node 0x104
    (.node 0x191 .nil .nil) (.node 0x230 .nil .nil))) (.node 0x9a (.node 0xdd
    (.node 0x174 .nil .nil) (.node 0x204 .nil .nil)) (.node 0x12a (.node 0x1a6 .nil .nil) .nil)))
    (.node 0x5d (.node 0x8d (.node 0xcc (.node 0x160 .nil .nil) (.node 0x1e4 .nil .nil))
    (.node 0x116 (.node 0x19e .nil .nil) (.node 0x23d .nil .nil))) (.node 0xae (.node 0xef
    (.node 0x184 .nil .nil) (.node 0x21d .nil .nil)) (.node 0x13f (.node 0x1ba .nil .nil) .nil))))
    (.node 0x39 (.node 0x51 (.node 0x85 (.node 0xc5 (.node 0x158 .nil .nil)
    (.node 0x1d9 .nil .nil)) (.node 0x10e (.node 0x198 .nil .nil) (.node 0x235 .nil .nil)))
    (.node 0x9f (.node 0xe8 (.node 0x17f .nil .nil) (.node 0x210 .nil .nil)) (.node 0x137
    (.node 0x1af .nil .nil) .nil))) (.node 0x69 (.node 0x94 (.node 0xd6 (.node 0x16c .nil .nil)
    (.node 0x1ed .nil .nil)) (.node 0x121 (.node 0x1a2 .nil .nil) (.node 0x245 .nil .nil)))
    (.node 0xb7 (.node 0xf9 (.node 0x18a .nil .nil) (.node 0x228 .nil .nil)) (.node 0x146
    (.node 0x1c7 .nil .nil) .nil))))) (.node 0x21 (.node 0x33 (.node 0x4b (.node 0x82 (.node 0xc2
    (.node 0x153 .nil .nil) (.node 0x1d7 .nil .nil)) (.node 0x109 (.node 0x194 .nil .nil)
    (.node 0x233 .nil .nil))) (.node 0x9d (.node 0xe2 (.node 0x17a .nil .nil)
    (.node 0x20a .nil .nil)) (.node 0x130 (.node 0x1ac .nil .nil) .nil))) (.node 0x63 (.node 0x91
    (.node 0xd1 (.node 0x164 .nil .nil) (.node 0x1ea .nil .nil)) (.node 0x11c
    (.node 0x1a0 .nil .nil) (.node 0x241 .nil .nil))) (.node 0xb4 (.node 0xf2
    (.node 0x187 .nil .nil) (.node 0x222 .nil .nil)) (.node 0x144 (.node 0x1bf .nil .nil) .nil))))
    (.node 0x3f (.node 0x57 (.node 0x89 (.node 0xc8 (.node 0x15d .nil .nil)
    (.node 0x1df .nil .nil)) (.node 0x111 (.node 0x19b .nil .nil) (.node 0x239 .nil .nil)))
    (.node 0xa5 (.node 0xec (.node 0x181 .nil .nil) (.node 0x217 .nil .nil)) (.node 0x13c
    (.node 0x1b6 .nil .nil) .nil))) (.node 0x6f (.node 0x97 (.node 0xda (.node 0x170 .nil .nil)
    (.node 0x1fe .nil .nil)) (.node 0x125 (.node 0x1a4 .nil .nil) .nil)) (.node 0xba (.node 0xfe
    (.node 0x18c .nil .nil) (.node 0x22c .nil .nil)) (.node 0x149
    (.node 0x1ca .nil .nil) .nil)))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [3, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (.node [2, 1, 2, 2, 3, 1]
    (.node [2, 1, 2] (.node [2, 2, 1] (.node [2, 3, 3, 3, 3, 3, 3, 3] (.node [2, 2, 0]
    (.node [2, 2, 2, 1] .nil .nil) (.node [2, 1] .nil .nil)) (.node [2, 1, 2]
    (.node [2, 2, 3, 1] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 3] (.node [0]
    (.node [2, 0] .nil .nil) (.node [2, 1, 2] .nil .nil)) (.node [2, 2, 1]
    (.node [1] .nil .nil) .nil))) (.node [2, 2, 1] (.node [2, 3] (.node [2, 1]
    (.node [2, 1] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 2, 1]
    (.node [1, 0] .nil .nil) (.node [2, 0] .nil .nil))) (.node [2, 2, 2, 2, 1, 0] (.node [2, 3]
    (.node [1] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [1]
    (.node [2, 1] .nil .nil) .nil)))) (.node [2, 2, 1] (.node [2, 1, 2] (.node [2, 3]
    (.node [2, 3] (.node [2, 1] .nil .nil) (.node [1] .nil .nil)) (.node [2, 1, 3]
    (.node [1, 1, 1] .nil .nil) (.node [1] .nil .nil))) (.node [2] (.node [2, 1, 2]
    (.node [2, 1] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 1]
    (.node [4, 1] .nil .nil) .nil))) (.node [2, 2, 1] (.node [2, 3] (.node [2, 1]
    (.node [2, 2, 3, 3, 1, 11, 0] .nil .nil) (.node [1] .nil .nil)) (.node [2, 4, 2]
    (.node [1] .nil .nil) (.node [1, 0] .nil .nil))) (.node [0] (.node [2, 1, 2, 0]
    (.node [2, 1] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [1]
    (.node [2, 1] .nil .nil) .nil))))) (.node [2, 2, 2, 1] (.node [2, 2, 1] (.node [2, 2, 1]
    (.node [2, 2, 3, 1] (.node [1] (.node [1] .nil .nil) (.node [2, 2, 3, 1] .nil .nil))
    (.node [2, 1, 3] (.node [1] .nil .nil) (.node [1] .nil .nil))) (.node [2, 3] (.node [2, 0]
    (.node [1, 1, 1, 1] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 3, 1]
    (.node [3, 3, 0] .nil .nil) .nil))) (.node [2, 1, 2] (.node [2, 3] (.node [2, 1]
    (.node [0] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [1, 0] (.node [1] .nil .nil)
    (.node [2, 0] .nil .nil))) (.node [2, 1, 0] (.node [2, 1] (.node [1] .nil .nil)
    (.node [4, 1] .nil .nil)) (.node [2, 2, 1] (.node [2, 2, 1] .nil .nil) .nil))))
    (.node [2, 1, 2] (.node [2, 2, 1] (.node [2, 3] (.node [4, 1] (.node [2, 1] .nil .nil)
    (.node [2, 1, 0] .nil .nil)) (.node [2, 2] (.node [2, 1] .nil .nil) (.node [1] .nil .nil)))
    (.node [1, 2, 2, 1] (.node [2, 3] (.node [1] .nil .nil) (.node [2, 1, 2, 2] .nil .nil))
    (.node [1, 2, 0] (.node [2, 1] .nil .nil) .nil))) (.node [2, 2, 1] (.node [2, 3]
    (.node [1, 2, 1] (.node [2, 0] .nil .nil) (.node [2, 1, 2, 1] .nil .nil)) (.node [2, 2]
    (.node [1] .nil .nil) .nil)) (.node [0] (.node [1] (.node [1] .nil .nil)
    (.node [2, 1] .nil .nil)) (.node [1] (.node [1] .nil .nil) .nil)))))) (.node [2, 2, 1]
    (.node [2, 1] (.node [2, 2, 2, 1] (.node [2, 1, 2] (.node [2, 3] (.node [2, 1]
    (.node [0] .nil .nil) (.node [2, 2, 2, 2, 4, 1] .nil .nil)) (.node [2, 0]
    (.node [4, 1] .nil .nil) (.node [2, 1] .nil .nil))) (.node [0] (.node [2, 1, 3]
    (.node [2, 0] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 1, 2]
    (.node [1, 1, 1] .nil .nil) .nil))) (.node [2, 2, 1] (.node [2, 0] (.node [1, 2, 1]
    (.node [2, 2, 3] .nil .nil) (.node [2, 1, 2] .nil .nil)) (.node [2, 1, 2, 0]
    (.node [1] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 1, 0] (.node [2]
    (.node [1, 1] .nil .nil) (.node [2, 1, 2] .nil .nil)) (.node [2, 1]
    (.node [2, 1] .nil .nil) .nil)))) (.node [2, 2, 1] (.node [2, 2, 1] (.node [2, 0] (.node [0]
    (.node [2, 1, 0] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [2] (.node [1] .nil .nil)
    (.node [2, 2, 3] .nil .nil))) (.node [2, 1] (.node [2, 0] (.node [1] .nil .nil)
    (.node [2, 2, 1] .nil .nil)) (.node [2, 1] (.node [2, 2, 2, 2, 1] .nil .nil) .nil)))
    (.node [2, 1, 2] (.node [0] (.node [0] (.node [2, 0] .nil .nil)
    (.node [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 0] .nil .nil)) (.node [4, 1] (.node [1] .nil .nil)
    (.node [1] .nil .nil))) (.node [2, 3] (.node [2, 2, 2, 1] (.node [1] .nil .nil)
    (.node [2, 0] .nil .nil)) (.node [1, 1] (.node [2, 1] .nil .nil) .nil)))))
    (.node [2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 1, 2] (.node [2, 2, 1] (.node [0] (.node [1]
    (.node [2, 2, 1] .nil .nil) (.node [1] .nil .nil)) (.node [2, 0] (.node [1] .nil .nil)
    (.node [3] .nil .nil))) (.node [0] (.node [2, 2, 1] (.node [1, 1, 1] .nil .nil)
    (.node [2, 1, 2] .nil .nil)) (.node [2, 2, 2, 3, 1] (.node [1] .nil .nil) .nil)))
    (.node [2, 2, 1] (.node [0] (.node [1, 2, 0] (.node [1] .nil .nil) (.node [2, 1] .nil .nil))
    (.node [2, 1] (.node [1] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 3] (.node [2, 2, 1]
    (.node [1] .nil .nil) (.node [2, 3, 1] .nil .nil)) (.node [1]
    (.node [2, 2, 2, 2, 2, 2] .nil .nil) .nil)))) (.node [2, 2, 1] (.node [2, 1, 2] (.node [2, 0]
    (.node [2, 1] (.node [0] .nil .nil) (.node [2, 1] .nil .nil)) (.node [2, 1]
    (.node [1] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 2, 1] (.node [0]
    (.node [1, 1] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [4, 1]
    (.node [2, 1] .nil .nil) .nil))) (.node [2, 3, 2, 1, 1] (.node [0] (.node [2, 1]
    (.node [2, 0] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 1]
    (.node [1] .nil .nil) .nil)) (.node [2, 3] (.node [2, 2, 1] (.node [1] .nil .nil)
    (.node [2, 0] .nil .nil)) (.node [2, 2, 4, 1] (.node [2] .nil .nil) .nil)))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffbb (.node 0x6dff81ffc0ffbb
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc00fd7 (.node 0x6dff81ffc0efff
    (.node 0xc2ba .nil .nil) (.node 0xc201 .nil .nil)) (.node 0x6dff81ffc0fd7b
    (.node 0x4008 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81ffc0ff7f
    (.node 0x0 (.node 0xc2b8 .nil .nil) (.node 0x6dff81ffc0fffb .nil .nil)) (.node 0x841a
    (.node 0x0 .nil .nil) .nil))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff3f .nil .nil) (.node 0x6dff81ffc0ff7e .nil .nil))
    (.node 0x6dff81ffc0ff7e (.node 0x0 .nil .nil) (.node 0x8000801018 .nil .nil)))
    (.node 0x800080101b (.node 0x6dff81ffc0ff7f (.node 0x0 .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x0 (.node 0xc2b9 .nil .nil) .nil))))
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc01fdf .nil .nil) (.node 0x0 .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x2010 .nil .nil) (.node 0x6dff81ffc0ff3f .nil .nil)))
    (.node 0x8000801018 (.node 0x6dff81ffc0ff3b (.node 0xc218 .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x841b (.node 0xc23a .nil .nil) .nil)))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc01fd7 .nil .nil) (.node 0x6dff81ffc07c79 .nil .nil)) (.node 0x849f
    (.node 0x0 .nil .nil) (.node 0x8000801018 .nil .nil))) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff3b (.node 0x8000 .nil .nil) (.node 0x6dff81ffc0fffb .nil .nil))
    (.node 0x0 (.node 0xc2b8 .nil .nil) .nil))))) (.node 0x6dff81ffc0effe (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffbf (.node 0x8 (.node 0x0 .nil .nil)
    (.node 0x4008 .nil .nil)) (.node 0x6dff81ffc0ff7f (.node 0x0 .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff3f
    (.node 0x238 .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x841b
    (.node 0x6dff81ffc00fd2 .nil .nil) .nil))) (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ff7f
    (.node 0x1008 (.node 0x6dff81ffc01fd7 .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil))
    (.node 0x0 (.node 0x0 .nil .nil) (.node 0x8000801018 .nil .nil))) (.node 0x8000801019
    (.node 0x6dff81ffc0ff7f (.node 0x0 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))
    (.node 0x841a (.node 0xc2b9 .nil .nil) .nil)))) (.node 0x6dff81ffc0ffbb
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc01fdf .nil .nil)) (.node 0x6dff81ffc0ff3f
    (.node 0x8000 .nil .nil) (.node 0x0 .nil .nil))) (.node 0x800080101c (.node 0x6dff81ffc0ff7f
    (.node 0x0 .nil .nil) (.node 0x6dff81ffc0effb .nil .nil)) (.node 0x801a
    (.node 0xc2b9 .nil .nil) .nil))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f (.node 0x1008
    (.node 0xc2b8 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x841e
    (.node 0x80018 .nil .nil) .nil)) (.node 0x6dff81ffc0ffff (.node 0x0 (.node 0x0 .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x0 (.node 0xc208 .nil .nil) .nil))))))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ff7f (.node 0x8 (.node 0xc2b8 .nil .nil)
    (.node 0x4201 .nil .nil)) (.node 0x6dff81ffc0fd7f (.node 0x2000 .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f
    (.node 0xc2b8 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x841b
    (.node 0x18 .nil .nil) .nil))) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffbf
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff3f .nil .nil) (.node 0x6dff81ffc0ff7b .nil .nil))
    (.node 0x6dff81ffc0ff3b (.node 0x0 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)))
    (.node 0x8000801019 (.node 0x6dff81ffc0ff3f (.node 0x1010 .nil .nil)
    (.node 0x6dff81ffc0fffb .nil .nil)) (.node 0x841e (.node 0xc2b9 .nil .nil) .nil))))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffbf
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc01fdf .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil))
    (.node 0x6dff81ffc0fd3f (.node 0x0 .nil .nil) (.node 0x6dff81ffc0ff3f .nil .nil)))
    (.node 0x800080101c (.node 0x6dff81ffc0ff3f (.node 0x0 .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x841a (.node 0xc23a .nil .nil) .nil)))
    (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff
    (.node 0xc2b8 .nil .nil) (.node 0x6dff81ffc07c79 .nil .nil)) (.node 0x841e
    (.node 0x0 .nil .nil) (.node 0x0 .nil .nil))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0f97f
    (.node 0x0 .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x10
    (.node 0xc208 .nil .nil) .nil))))) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffbb
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe (.node 0x0 (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x0 .nil .nil)) (.node 0x6dff81ffc0fd3f (.node 0x0 .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7e
    (.node 0x10 .nil .nil) (.node 0x6dff81ffc0fffb .nil .nil)) (.node 0x841f
    (.node 0x0 .nil .nil) .nil))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0x1008
    (.node 0x0 .nil .nil) (.node 0x6dff81ffc07c79 .nil .nil)) (.node 0x849f (.node 0x0 .nil .nil)
    (.node 0x8000801018 .nil .nil))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7e
    (.node 0x0 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x0
    (.node 0xc2bc .nil .nil) .nil)))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0ffbf (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff3f .nil .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff7f (.node 0x0 .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x800080101d (.node 0x6dff81ffc0ff3f
    (.node 0x1010 .nil .nil) (.node 0x6dff81ffc0efff .nil .nil)) (.node 0x841e
    (.node 0xc2b9 .nil .nil) .nil))) (.node 0x8000801010 (.node 0x6dff81ffc0ffff (.node 0x1008
    (.node 0xc2b8 .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x841a
    (.node 0x0 .nil .nil) .nil)) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7e
    (.node 0x0 .nil .nil) (.node 0x8000801018 .nil .nil)) (.node 0xc6ba
    (.node 0xc200 .nil .nil) .nil)))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b236 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 581)

@[cfg_block] noncomputable def b235 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 579) (ForAllInputs (DataRmwPre (π.pc code 579) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 579) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 579) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 30, RegMap.args [(3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] 56⟩))

@[cfg_block] noncomputable def b234 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 577) (cmpMImm8Effect (π.pc code 577) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 577) (ForAllInputs (DataLoadPre (π.pc code 577) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 577) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 577) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 30, RegMap.args [(3, 3), (4, 4), (12, 12), (20, 55), (23, 23), (39, 39)] 58⟩ ⟨.local 235, RegMap.args [(3, 3), (4, 4), (12, 12), (20, 55), (23, 23), (39, 39)] 58⟩))))

@[cfg_block] noncomputable def b233 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 575) (movR32Imm32Effect (π.pc code 575) 5 2 0x6) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 575) (fun s => s.RIP = (π.pc code 575)) (movR32Imm32Effect (π.pc code 575) 5 2 0x6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 52, RegMap.args [(2, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] 57⟩)))

@[cfg_block] noncomputable def b232 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 573) (testR32R32Effect (π.pc code 573) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 573) (fun s => s.RIP = (π.pc code 573)) (testR32R32Effect (π.pc code 573) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 224, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 233, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b231 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 571) (movR32Imm32Effect (π.pc code 571) 5 2 0x5) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 571) (fun s => s.RIP = (π.pc code 571)) (movR32Imm32Effect (π.pc code 571) 5 2 0x5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 52, RegMap.args [(2, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] 57⟩)))

@[cfg_block] noncomputable def b230 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 569) (testR32R32Effect (π.pc code 569) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 569) (fun s => s.RIP = (π.pc code 569)) (testR32R32Effect (π.pc code 569) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 224, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 231, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b229 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 568)

@[cfg_block] noncomputable def b228 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 565) (xorR32R32Effect (π.pc code 565) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 565) (fun s => s.RIP = (π.pc code 565)) (xorR32R32Effect (π.pc code 565) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 566) (movR64R64Effect (π.pc code 566) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 566) (fun s => s.RIP = (π.pc code 566)) (movR64R64Effect (π.pc code 566) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 567) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 568)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 567) (ForAllInputs (DataPushPre (π.pc code 567))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 568)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 568⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 229, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b227 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 564) (ForAllInputs (DataStorePre (π.pc code 564) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 564) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 564) 6 (.base 0 .none) 0x16) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 228, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b226 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 563) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 564)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 563) (ForAllInputs (DataPushPre (π.pc code 563))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 564)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 564⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 227, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b225 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 562) (ForAllInputs (DataRmwPre (π.pc code 562) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 562) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 562) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 226, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b224 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 560) (cmpMImm8Effect (π.pc code 560) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 560) (ForAllInputs (DataLoadPre (π.pc code 560) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 560) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 560) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 226, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 225, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b223 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 558) (testR32R32Effect (π.pc code 558) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 558) (fun s => s.RIP = (π.pc code 558)) (testR32R32Effect (π.pc code 558) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 51, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 224, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b222 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 556) (movR32Imm32Effect (π.pc code 556) 5 2 0x7) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 556) (fun s => s.RIP = (π.pc code 556)) (movR32Imm32Effect (π.pc code 556) 5 2 0x7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 52, RegMap.args [(2, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] 57⟩)))

@[cfg_block] noncomputable def b221 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 554) (testR32R32Effect (π.pc code 554) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 554) (fun s => s.RIP = (π.pc code 554)) (testR32R32Effect (π.pc code 554) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 224, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 222, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b220 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 552) (addR64Imm8Effect (π.pc code 552) 12 0x1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 552) (fun s => s.RIP = (π.pc code 552)) (addR64Imm8Effect (π.pc code 552) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 215, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b219 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 549) (movR64Imm64Effect (π.pc code 549) 2 0x3ffffff43ffffff) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 549) (fun s => s.RIP = (π.pc code 549)) (movR64Imm64Effect (π.pc code 549) 2 0x3ffffff43ffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 550) (btR64R64Effect (π.pc code 550) 4 2 0) (Reg.operands [.gpr 2, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .CF)) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 550) (fun s => s.RIP = (π.pc code 550)) (btR64R64Effect (π.pc code 550) 4 2 0) (Reg.operands [.gpr 2, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 0]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 71, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 220, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b218 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 546) (subR32Imm8Effect (π.pc code 546) 3 0 0x41) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 546) (fun s => s.RIP = (π.pc code 546)) (subR32Imm8Effect (π.pc code 546) 3 0 0x41) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 547) (cmpR32Imm8Effect (π.pc code 547) 3 0 0x39) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 547) (cmpR32Imm8Effect (π.pc code 547) 3 0 0x39) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 547) (fun s => s.RIP = (π.pc code 547)) (cmpR32Imm8Effect (π.pc code 547) 3 0 0x39) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 71, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 219, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b217 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 544) (cmpR32Imm8Effect (π.pc code 544) 3 0 0x39) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 544) (cmpR32Imm8Effect (π.pc code 544) 3 0 0x39) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[0]
    (.letOp (n := 57) (.out (π.pc code 544) (cmpR32Imm8Effect (π.pc code 544) 3 0 0x39) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 544) (fun s => s.RIP = (π.pc code 544)) (cmpR32Imm8Effect (π.pc code 544) 3 0 0x39) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 69, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 218, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b216 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 541) (leaR64Effect (π.pc code 541) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 541) (fun s => s.RIP = (π.pc code 541)) (leaR64Effect (π.pc code 541) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 542) (ForAllInputs (DataStorePre (π.pc code 542) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 542) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 542) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 543) (movzxR32M8Effect (π.pc code 543) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 543) (ForAllInputs (DataLoadPre (π.pc code 543) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 543) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 543) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 217, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b215 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 538) (movR64M64Effect (π.pc code 538) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 538) (ForAllInputs (DataLoadPre (π.pc code 538) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 538) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 538) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 539) (cmpR64M64Effect (π.pc code 539) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 539) (ForAllInputs (DataLoadPre (π.pc code 539) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 539) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 539) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 67, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 216, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b214 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 535) (movR32Imm32Effect (π.pc code 535) 6 12 0x1) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 535) (fun s => s.RIP = (π.pc code 535)) (movR32Imm32Effect (π.pc code 535) 6 12 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 536) (testR8R8Effect (π.pc code 536) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 536) (fun s => s.RIP = (π.pc code 536)) (testR8R8Effect (π.pc code 536) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 64, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 215, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b213 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 531) (leaR64Effect (π.pc code 531) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 531) (fun s => s.RIP = (π.pc code 531)) (leaR64Effect (π.pc code 531) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 532) (ForAllInputs (DataStorePre (π.pc code 532) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 532) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 532) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 533) (cmpM8Imm8Effect (π.pc code 533) 3 (.base 0 .none) 0x28) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 533) (ForAllInputs (DataLoadPre (π.pc code 533) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 533) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 533) 3 (.base 0 .none) 0x28) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.out (π.pc code 534) (atFlags (condHolds 5) (setccR8Effect (π.pc code 534) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[0, 58]
    (.letOp (n := 61) (.exec (π.pc code 534) (fun s => s.RIP = (π.pc code 534)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 534) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[0, 58]
    (.terminate (.br ⟨.local 214, RegMap.args [(0, 60), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b212 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 528) (movR64M64Effect (π.pc code 528) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 528) (ForAllInputs (DataLoadPre (π.pc code 528) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 528) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 528) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 529) (cmpR64M64Effect (π.pc code 529) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 529) (ForAllInputs (DataLoadPre (π.pc code 529) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 529) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 529) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 62, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 213, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b211 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 525) (orR32Imm8Effect (π.pc code 525) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 525) (fun s => s.RIP = (π.pc code 525)) (orR32Imm8Effect (π.pc code 525) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 526) (cmpR32Imm8Effect (π.pc code 526) 3 0 0x6e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 526) (fun s => s.RIP = (π.pc code 526)) (cmpR32Imm8Effect (π.pc code 526) 3 0 0x6e) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 224, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 212, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b210 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 522) (leaR64Effect (π.pc code 522) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 522) (fun s => s.RIP = (π.pc code 522)) (leaR64Effect (π.pc code 522) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 523) (ForAllInputs (DataStorePre (π.pc code 523) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 523) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 523) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 524) (movzxR32M8Effect (π.pc code 524) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 524) (ForAllInputs (DataLoadPre (π.pc code 524) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 524) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 524) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 211, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b209 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 519) (movR64M64Effect (π.pc code 519) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 519) (ForAllInputs (DataLoadPre (π.pc code 519) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 519) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 519) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 520) (cmpMREffect (π.pc code 520) 7 64 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 520) (ForAllInputs (DataLoadPre (π.pc code 520) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 520) + BitVec.ofNat 64 7)) 8)) (cmpMREffect (π.pc code 520) 7 64 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 60, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 210, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b208 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 516) (orR32Imm8Effect (π.pc code 516) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 516) (fun s => s.RIP = (π.pc code 516)) (orR32Imm8Effect (π.pc code 516) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 517) (cmpR32Imm8Effect (π.pc code 517) 3 0 0x61) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 517) (fun s => s.RIP = (π.pc code 517)) (cmpR32Imm8Effect (π.pc code 517) 3 0 0x61) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 224, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 209, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b207 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 513) (leaR64Effect (π.pc code 513) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 513) (fun s => s.RIP = (π.pc code 513)) (leaR64Effect (π.pc code 513) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 514) (ForAllInputs (DataStorePre (π.pc code 514) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 514) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 514) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 515) (movzxR32M8Effect (π.pc code 515) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 515) (ForAllInputs (DataLoadPre (π.pc code 515) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 515) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 515) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 208, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b206 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 510) (movR64M64Effect (π.pc code 510) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 510) (ForAllInputs (DataLoadPre (π.pc code 510) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 510) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 510) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 511) (cmpMREffect (π.pc code 511) 7 64 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 511) (ForAllInputs (DataLoadPre (π.pc code 511) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 511) + BitVec.ofNat 64 7)) 8)) (cmpMREffect (π.pc code 511) 7 64 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 58, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 207, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b205 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 506) (testR32R32Effect (π.pc code 506) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 506) (fun s => s.RIP = (π.pc code 506)) (testR32R32Effect (π.pc code 506) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.exec (π.pc code 507) (ForAllInputs (DataStorePre (π.pc code 507) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s ((π.pc code 507) + BitVec.ofNat 64 5)) 1)) (atFlags (condHolds 5) (setccM8Effect (π.pc code 507) 5 (.sib 4 none 0 (.d8 0x5b)))) (Reg.operands [.flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF, .gpr 4] [.ZF])) #v[4, 55]
    (.letOp (n := 58) (.out (π.pc code 508) (cmpR32Imm8Effect (π.pc code 508) 3 0 0x6e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 508) (fun s => s.RIP = (π.pc code 508)) (cmpR32Imm8Effect (π.pc code 508) 3 0 0x6e) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.pure (condOp 5)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 198, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 206, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b204 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 493) (addR64Imm8Effect (π.pc code 493) 4 0x68) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 493) (fun s => s.RIP = (π.pc code 493)) (addR64Imm8Effect (π.pc code 493) 4 0x68) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 494) (movR32R32Effect (π.pc code 494) 3 9 5) (EffectPart.reads (.reg (.gpr 9)) [.gpr 5] []) (.reg (.gpr 9))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 494) (fun s => s.RIP = (π.pc code 494)) (movR32R32Effect (π.pc code 494) 3 9 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 495) (movR32R32Effect (π.pc code 495) 3 8 12) (EffectPart.reads (.reg (.gpr 8)) [.gpr 12] []) (.reg (.gpr 8))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 495) (fun s => s.RIP = (π.pc code 495)) (movR32R32Effect (π.pc code 495) 3 8 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 496) (movR32R32Effect (π.pc code 496) 3 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 496) (fun s => s.RIP = (π.pc code 496)) (movR32R32Effect (π.pc code 496) 3 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.out (π.pc code 497) (movR32R32Effect (π.pc code 497) 3 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 64) (.exec (π.pc code 497) (fun s => s.RIP = (π.pc code 497)) (movR32R32Effect (π.pc code 497) 3 2 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 65) (.out (π.pc code 498) (movR64R64Effect (π.pc code 498) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 66) (.exec (π.pc code 498) (fun s => s.RIP = (π.pc code 498)) (movR64R64Effect (π.pc code 498) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 67) (.out (π.pc code 499) (popR64Effect (π.pc code 499) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 68) (.out (π.pc code 499) (popR64Effect (π.pc code 499) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 69) (.exec (π.pc code 499) (ForAllInputs (DataPopPre (π.pc code 499))) (popR64Effect (π.pc code 499) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 70) (.out (π.pc code 500) (popR64Effect (π.pc code 500) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[68]
    (.letOp (n := 71) (.out (π.pc code 500) (popR64Effect (π.pc code 500) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 500) (ForAllInputs (DataPopPre (π.pc code 500))) (popR64Effect (π.pc code 500) 1 5) (Reg.operands [.gpr 4] [])) #v[68]
    (.letOp (n := 73) (.out (π.pc code 501) (popR64Effect (π.pc code 501) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[71]
    (.letOp (n := 74) (.out (π.pc code 501) (popR64Effect (π.pc code 501) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 501) (ForAllInputs (DataPopPre (π.pc code 501))) (popR64Effect (π.pc code 501) 2 12) (Reg.operands [.gpr 4] [])) #v[71]
    (.letOp (n := 76) (.out (π.pc code 502) (popR64Effect (π.pc code 502) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[74]
    (.letOp (n := 77) (.out (π.pc code 502) (popR64Effect (π.pc code 502) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[74]
    (.letOp (n := 78) (.exec (π.pc code 502) (ForAllInputs (DataPopPre (π.pc code 502))) (popR64Effect (π.pc code 502) 2 13) (Reg.operands [.gpr 4] [])) #v[74]
    (.letOp (n := 79) (.out (π.pc code 503) (popR64Effect (π.pc code 503) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[77]
    (.letOp (n := 80) (.out (π.pc code 503) (popR64Effect (π.pc code 503) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[77]
    (.letOp (n := 81) (.exec (π.pc code 503) (ForAllInputs (DataPopPre (π.pc code 503))) (popR64Effect (π.pc code 503) 2 14) (Reg.operands [.gpr 4] [])) #v[77]
    (.letOp (n := 82) (.out (π.pc code 504) (popR64Effect (π.pc code 504) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[80]
    (.letOp (n := 83) (.out (π.pc code 504) (popR64Effect (π.pc code 504) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[80]
    (.letOp (n := 84) (.exec (π.pc code 504) (ForAllInputs (DataPopPre (π.pc code 504))) (popR64Effect (π.pc code 504) 2 15) (Reg.operands [.gpr 4] [])) #v[80]
    (.terminate (.br ⟨.fn "decfloat", RegMap.args [(0, 0), (1, 61), (2, 63), (3, 67), (4, 83), (5, 70), (6, 6), (7, 65), (8, 59), (9, 57), (10, 10), (11, 11), (12, 73), (13, 76), (14, 79), (15, 82), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b203 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 492) (ForAllInputs (DataRmwPre (π.pc code 492) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 492) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 492) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 204, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b202 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 490) (cmpMImm8Effect (π.pc code 490) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 490) (ForAllInputs (DataLoadPre (π.pc code 490) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 490) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 490) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 204, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 203, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b201 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 487) (orR32Imm8Effect (π.pc code 487) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 487) (fun s => s.RIP = (π.pc code 487)) (orR32Imm8Effect (π.pc code 487) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 488) (cmpR32Imm8Effect (π.pc code 488) 3 0 0x78) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 488) (fun s => s.RIP = (π.pc code 488)) (cmpR32Imm8Effect (π.pc code 488) 3 0 0x78) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 82, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 202, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b200 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 484) (leaR64Effect (π.pc code 484) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 484) (fun s => s.RIP = (π.pc code 484)) (leaR64Effect (π.pc code 484) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 485) (ForAllInputs (DataStorePre (π.pc code 485) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 485) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 485) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 486) (movzxR32M8Effect (π.pc code 486) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 486) (ForAllInputs (DataLoadPre (π.pc code 486) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 486) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 486) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 201, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b199 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 481) (movR64M64Effect (π.pc code 481) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 481) (ForAllInputs (DataLoadPre (π.pc code 481) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 481) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 481) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 482) (cmpR64M64Effect (π.pc code 482) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 482) (ForAllInputs (DataLoadPre (π.pc code 482) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 482) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 482) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 80, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 200, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b198 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 479) (cmpR32Imm8Effect (π.pc code 479) 3 6 0x30) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 479) (fun s => s.RIP = (π.pc code 479)) (cmpR32Imm8Effect (π.pc code 479) 3 6 0x30) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 204, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 199, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b197 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 476) (subR64Imm8Effect (π.pc code 476) 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 476) (fun s => s.RIP = (π.pc code 476)) (subR64Imm8Effect (π.pc code 476) 0 0x3) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 477) (ForAllInputs (DataStorePre (π.pc code 477) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 477) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 477) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 139, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b196 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 473) (cmpM8Imm8Effect (π.pc code 473) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 473) (ForAllInputs (DataLoadPre (π.pc code 473) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s ((π.pc code 473) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 473) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 474) (movR64M64Effect (π.pc code 474) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 474) (ForAllInputs (DataLoadPre (π.pc code 474) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 474) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 474) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 135, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 197, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b195 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 472)

@[cfg_block] noncomputable def b194 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 471)

@[cfg_block] noncomputable def b193 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 467) (leaR32Effect (π.pc code 467) 4 0 (.base 14 (.d8 0x80))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 467) (fun s => s.RIP = (π.pc code 467)) (leaR32Effect (π.pc code 467) 4 0 (.base 14 (.d8 0x80))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 468) (cdqeEffect (π.pc code 468) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 468) (fun s => s.RIP = (π.pc code 468)) (cdqeEffect (π.pc code 468) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 469) (cmpR64R64Effect (π.pc code 469) 3 0) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 0] []) (.flag .SF)) #v[3, 57]
    (.letOp (n := 60) (.out (π.pc code 469) (cmpR64R64Effect (π.pc code 469) 3 0) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 0] []) (.flag .OF)) #v[3, 57]
    (.letOp (n := 61) (.exec (π.pc code 469) (fun s => s.RIP = (π.pc code 469)) (cmpR64R64Effect (π.pc code 469) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 57]
    (.letOp (n := 62) (.pure (condOp 12)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 151, RegMap.args [(0, 57), (3, 3), (14, 14), (20, 59), (21, 60)] 63⟩ ⟨.local 194, RegMap.args [(0, 57), (3, 3), (14, 14), (20, 59), (21, 60)] 63⟩)))))))))

@[cfg_block] noncomputable def b192 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 461) (leaR64Effect (π.pc code 461) 3 (.sib 0 (some 9) 2 (.d8 0xe0))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0, .gpr 9] []) (.reg (.gpr 3))) #v[0, 9]
    (.letOp (n := 56) (.exec (π.pc code 461) (fun s => s.RIP = (π.pc code 461)) (leaR64Effect (π.pc code 461) 3 (.sib 0 (some 9) 2 (.d8 0xe0))) (Reg.operands [.gpr 0, .gpr 9] [])) #v[0, 9]
    (.letOp (n := 57) (.out (π.pc code 462) (movR32R32Effect (π.pc code 462) 3 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 462) (fun s => s.RIP = (π.pc code 462)) (movR32R32Effect (π.pc code 462) 3 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 463) (negR32Effect (π.pc code 463) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 463) (fun s => s.RIP = (π.pc code 463)) (negR32Effect (π.pc code 463) 2 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 464) (cdqeEffect (π.pc code 464) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 464) (fun s => s.RIP = (π.pc code 464)) (cdqeEffect (π.pc code 464) 2) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 465) (cmpR64R64Effect (π.pc code 465) 3 0) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 0] []) (.flag .ZF)) #v[55, 61]
    (.letOp (n := 64) (.out (π.pc code 465) (cmpR64R64Effect (π.pc code 465) 3 0) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 0] []) (.flag .SF)) #v[55, 61]
    (.letOp (n := 65) (.out (π.pc code 465) (cmpR64R64Effect (π.pc code 465) 3 0) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 0] []) (.flag .OF)) #v[55, 61]
    (.letOp (n := 66) (.exec (π.pc code 465) (fun s => s.RIP = (π.pc code 465)) (cmpR64R64Effect (π.pc code 465) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[55, 61]
    (.letOp (n := 67) (.pure (condOp 15)) #v[63, 64, 65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 149, RegMap.args [(0, 61), (3, 55), (9, 9), (14, 14), (19, 63), (20, 64), (21, 65)] 68⟩ ⟨.local 193, RegMap.args [(0, 61), (3, 55), (9, 9), (14, 14), (19, 63), (20, 64), (21, 65)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b191 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 459) (testR32R32Effect (π.pc code 459) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 56) (.exec (π.pc code 459) (fun s => s.RIP = (π.pc code 459)) (testR32R32Effect (π.pc code 459) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 138, RegMap.args [(0, 0), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 192, RegMap.args [(0, 0), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b190 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 458) (xorR32R32Effect (π.pc code 458) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 458) (fun s => s.RIP = (π.pc code 458)) (xorR32R32Effect (π.pc code 458) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 191, RegMap.args [(0, 55), (9, 9), (14, 14), (15, 15)] 57⟩)))

@[cfg_block] noncomputable def b189 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 457) (ForAllInputs (DataRmwPre (π.pc code 457) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 457) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 457) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 190, RegMap.args [(3, 3), (9, 9), (14, 14), (15, 15)] 56⟩))

@[cfg_block] noncomputable def b188 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 455) (cmpMImm8Effect (π.pc code 455) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 455) (ForAllInputs (DataLoadPre (π.pc code 455) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 455) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 455) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 190, RegMap.args [(3, 3), (9, 9), (14, 14), (15, 15), (20, 55)] 58⟩ ⟨.local 189, RegMap.args [(3, 3), (9, 9), (14, 14), (15, 15), (20, 55)] 58⟩))))

@[cfg_block] noncomputable def b187 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 453) (cmpR32Imm8Effect (π.pc code 453) 3 7 0x70) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 453) (fun s => s.RIP = (π.pc code 453)) (cmpR32Imm8Effect (π.pc code 453) 3 7 0x70) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 145, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 188, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b186 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 447) (movR32R32Effect (π.pc code 447) 3 8 15) (EffectPart.reads (.reg (.gpr 8)) [.gpr 15] []) (.reg (.gpr 8))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 447) (fun s => s.RIP = (π.pc code 447)) (movR32R32Effect (π.pc code 447) 3 8 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 448) (xorR32R32Effect (π.pc code 448) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 448) (fun s => s.RIP = (π.pc code 448)) (xorR32R32Effect (π.pc code 448) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 449) (shlR32Effect (π.pc code 449) 4 8 24) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 449) (fun s => s.RIP = (π.pc code 449)) (shlR32Effect (π.pc code 449) 4 8 24) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 450) (cmpR64Imm8Effect (π.pc code 450) 2 0x6) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 450) (fun s => s.RIP = (π.pc code 450)) (cmpR64Imm8Effect (π.pc code 450) 2 0x6) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 63) (.out (π.pc code 451) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 451) 4 0 8)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[57, 59, 61]
    (.letOp (n := 64) (.exec (π.pc code 451) (fun s => s.RIP = (π.pc code 451)) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 451) 4 0 8)) (Reg.operands [.gpr 0, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[57, 59, 61]
    (.letOp (n := 65) (.out (π.pc code 452) (movR32R32Effect (π.pc code 452) 3 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 452) (fun s => s.RIP = (π.pc code 452)) (movR32R32Effect (π.pc code 452) 3 15 0) (Reg.operands [.gpr 0] [])) #v[63]
    (.terminate (.br ⟨.local 187, RegMap.args [(0, 63), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 59), (9, 9), (14, 14), (15, 65), (19, 61)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b185 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 444) (leaR64Effect (π.pc code 444) 2 (.base 0 (.d8 0x5))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 444) (fun s => s.RIP = (π.pc code 444)) (leaR64Effect (π.pc code 444) 2 (.base 0 (.d8 0x5))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 445) (cmpR64Imm8Effect (π.pc code 445) 0 0x3) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 445) (fun s => s.RIP = (π.pc code 445)) (cmpR64Imm8Effect (π.pc code 445) 0 0x3) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 144, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 57)] 60⟩ ⟨.local 186, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 57)] 60⟩))))))

@[cfg_block] noncomputable def b184 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 442) (cmpR64Imm8Effect (π.pc code 442) 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 442) (fun s => s.RIP = (π.pc code 442)) (cmpR64Imm8Effect (π.pc code 442) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 143, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 185, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b183 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 440) (cmpR64Imm8Effect (π.pc code 440) 0 0x5) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 440) (fun s => s.RIP = (π.pc code 440)) (cmpR64Imm8Effect (π.pc code 440) 0 0x5) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 142, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 184, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b182 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 438) (cmpR64Imm8Effect (π.pc code 438) 0 0x6) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 438) (fun s => s.RIP = (π.pc code 438)) (cmpR64Imm8Effect (π.pc code 438) 0 0x6) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 141, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 183, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b181 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 436) (cmpR64Imm8Effect (π.pc code 436) 0 0x7) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 436) (fun s => s.RIP = (π.pc code 436)) (cmpR64Imm8Effect (π.pc code 436) 0 0x7) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 140, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 182, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b180 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 431) (shlR32Effect (π.pc code 431) 4 15 4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 431) (fun s => s.RIP = (π.pc code 431)) (shlR32Effect (π.pc code 431) 4 15 4) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 432) (leaR64Effect (π.pc code 432) 0 (.base 1 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 432) (fun s => s.RIP = (π.pc code 432)) (leaR64Effect (π.pc code 432) 0 (.base 1 (.d8 0x1))) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 433) (movR32Imm32Effect (π.pc code 433) 5 7 0x2e) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 433) (fun s => s.RIP = (π.pc code 433)) (movR32Imm32Effect (π.pc code 433) 5 7 0x2e) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 434) (cmpR64Imm8Effect (π.pc code 434) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 434) (fun s => s.RIP = (π.pc code 434)) (cmpR64Imm8Effect (π.pc code 434) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 188, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (9, 9), (14, 14), (15, 55), (19, 61)] 64⟩ ⟨.local 181, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (9, 9), (14, 14), (15, 55), (19, 61)] 64⟩))))))))))

@[cfg_block] noncomputable def b179 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 429) (cmpR64Imm8Effect (π.pc code 429) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 429) (cmpR64Imm8Effect (π.pc code 429) 1 0x7) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 57) (.out (π.pc code 429) (cmpR64Imm8Effect (π.pc code 429) 1 0x7) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 429) (fun s => s.RIP = (π.pc code 429)) (cmpR64Imm8Effect (π.pc code 429) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 188, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 180, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b178 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 428)

@[cfg_block] noncomputable def b177 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 425) (popR64Effect (π.pc code 425) 1 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 425) (popR64Effect (π.pc code 425) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 425) (ForAllInputs (DataPopPre (π.pc code 425))) (popR64Effect (π.pc code 425) 1 0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 426) (popR64Effect (π.pc code 426) 1 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 426) (popR64Effect (π.pc code 426) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 426) (ForAllInputs (DataPopPre (π.pc code 426))) (popR64Effect (π.pc code 426) 1 2) (Reg.operands [.gpr 4] [])) #v[56]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 55), (1, 1), (2, 58), (4, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b176 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 422) (fun s => s.RIP = (π.pc code 422)) (subR64Imm8Effect (π.pc code 422) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 423) (fun s => s.RIP = (π.pc code 423)) (movR32R32Effect (π.pc code 423) 2 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (cutBlock (π.pc code 424)))

@[cfg_block] noncomputable def b175 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 421)

@[cfg_block] noncomputable def b174 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 420)

@[cfg_block] noncomputable def b173 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 176, RegMap.args (entryMap (live 173)) 56⟩ ⟨.local 174, RegMap.args (entryMap (live 173)) 56⟩))

@[cfg_block] noncomputable def b172 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 418)

@[cfg_block] noncomputable def b171 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 417)

@[cfg_block] noncomputable def b170 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 416)

@[cfg_block] noncomputable def b169 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 415)

@[cfg_block] noncomputable def b168 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 414)

@[cfg_block] noncomputable def b167 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 412) (fun s => s.RIP = (π.pc code 412)) (xorR32R32Effect (π.pc code 412) 3 13 13) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 161, RegMap.args [] 56⟩))

@[cfg_block] noncomputable def b166 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 411)

@[cfg_block] noncomputable def b165 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 409) (testR8Imm8Effect (π.pc code 409) 15 0x1) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 409) (fun s => s.RIP = (π.pc code 409)) (testR8Imm8Effect (π.pc code 409) 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 171, RegMap.args [(15, 15), (19, 55)] 58⟩ ⟨.local 166, RegMap.args [(15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b164 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 408)

@[cfg_block] noncomputable def b163 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 405) (fun s => s.RIP = (π.pc code 405)) (addR64Imm8Effect (π.pc code 405) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 406) (fun s => s.RIP = (π.pc code 406)) (cmpR32Imm8Effect (π.pc code 406) 4 13 0x1f) (Reg.operands [.gpr 13] [])) #v[13]
    (cutBlock (π.pc code 407)))

@[cfg_block] noncomputable def b162 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 404)

@[cfg_block] noncomputable def b161 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 403)

@[cfg_block] noncomputable def b160 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 401) (cmpR32Imm8Effect (π.pc code 401) 4 13 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 56) (.out (π.pc code 401) (cmpR32Imm8Effect (π.pc code 401) 4 13 0x3f) (EffectPart.reads (.flag .SF) [.gpr 13] []) (.flag .SF)) #v[13]
    (.letOp (n := 57) (.out (π.pc code 401) (cmpR32Imm8Effect (π.pc code 401) 4 13 0x3f) (EffectPart.reads (.flag .OF) [.gpr 13] []) (.flag .OF)) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 401) (fun s => s.RIP = (π.pc code 401)) (cmpR32Imm8Effect (π.pc code 401) 4 13 0x3f) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 168, RegMap.args [(13, 13), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 161, RegMap.args [(13, 13), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b159 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 397) (movR32R32Effect (π.pc code 397) 3 13 3) (EffectPart.reads (.reg (.gpr 13)) [.gpr 3] []) (.reg (.gpr 13))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 397) (fun s => s.RIP = (π.pc code 397)) (movR32R32Effect (π.pc code 397) 3 13 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 398) (subR32R32Effect (π.pc code 398) 3 13 14) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 14] []) (.reg (.gpr 13))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 398) (fun s => s.RIP = (π.pc code 398)) (subR32R32Effect (π.pc code 398) 3 13 14) (Reg.operands [.gpr 13, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 399) (addR32Imm8Effect (π.pc code 399) 4 13 0x20) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[57]
    (.letOp (n := 60) (.out (π.pc code 399) (addR32Imm8Effect (π.pc code 399) 4 13 0x20) (EffectPart.reads (.flag .SF) [.gpr 13] []) (.flag .SF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 399) (fun s => s.RIP = (π.pc code 399)) (addR32Imm8Effect (π.pc code 399) 4 13 0x20) (Reg.operands [.gpr 13] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 8)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 167, RegMap.args [(3, 3), (13, 59), (14, 14), (20, 60)] 63⟩ ⟨.local 160, RegMap.args [(3, 3), (13, 59), (14, 14), (20, 60)] 63⟩)))))))))

@[cfg_block] noncomputable def b158 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 396)

@[cfg_block] noncomputable def b157 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 395)

@[cfg_block] noncomputable def b156 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 394)

@[cfg_block] noncomputable def b155 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 392) (testR32R32Effect (π.pc code 392) 3 15 15) (EffectPart.reads (.flag .SF) [.gpr 15, .gpr 15] []) (.flag .SF)) #v[15, 15]
    (.letOp (n := 56) (.exec (π.pc code 392) (fun s => s.RIP = (π.pc code 392)) (testR32R32Effect (π.pc code 392) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 158, RegMap.args [(15, 15), (20, 55)] 58⟩ ⟨.local 156, RegMap.args [(15, 15), (20, 55)] 58⟩))))

@[cfg_block] noncomputable def b154 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 391)

@[cfg_block] noncomputable def b153 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 390)

@[cfg_block] noncomputable def b152 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 388) (ForAllInputs (DataStorePre (π.pc code 388) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 388) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 388) 12 (.sib 4 none 0 .none)) (Reg.operands [.gpr 12, .gpr 4] [])) #v[12, 4]
    (cutBlock (π.pc code 389))

@[cfg_block] noncomputable def b151 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 387)

@[cfg_block] noncomputable def b150 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 385) (ForAllInputs (DataStorePre (π.pc code 385) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 385) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 385) 12 (.sib 4 none 0 .none)) (Reg.operands [.gpr 12, .gpr 4] [])) #v[12, 4]
    (cutBlock (π.pc code 386))

@[cfg_block] noncomputable def b149 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 384)

@[cfg_block] noncomputable def b148 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 383)

@[cfg_block] noncomputable def b147 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 381) (cmpM8Imm8Effect (π.pc code 381) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 381) (ForAllInputs (DataLoadPre (π.pc code 381) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s ((π.pc code 381) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 381) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 188, RegMap.args [(3, 3), (4, 4), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩ ⟨.local 148, RegMap.args [(3, 3), (4, 4), (9, 9), (14, 14), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b146 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 378) (fun s => s.RIP = (π.pc code 378)) (movR32Imm32Effect (π.pc code 378) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.exec (π.pc code 379) (ForAllInputs (DataLoadPre (π.pc code 379) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 379) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 379) 9 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (cutBlock (π.pc code 380)))

@[cfg_block] noncomputable def b145 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 374) (fun s => s.RIP = (π.pc code 374)) (movR32R32Effect (π.pc code 374) 2 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 375) (fun s => s.RIP = (π.pc code 375)) (movR64R64Effect (π.pc code 375) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 376) (ForAllInputs (DataStorePre (π.pc code 376) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 376) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 376) 9 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (cutBlock (π.pc code 377))))

@[cfg_block] noncomputable def b144 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 372) (shlR32Effect (π.pc code 372) 4 15 20) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 372) (fun s => s.RIP = (π.pc code 372)) (shlR32Effect (π.pc code 372) 4 15 20) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.terminate (.br ⟨.local 187, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] 57⟩)))

@[cfg_block] noncomputable def b143 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 370) (shlR32Effect (π.pc code 370) 4 15 16) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 370) (fun s => s.RIP = (π.pc code 370)) (shlR32Effect (π.pc code 370) 4 15 16) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.terminate (.br ⟨.local 187, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] 57⟩)))

@[cfg_block] noncomputable def b142 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 368) (shlR32Effect (π.pc code 368) 4 15 12) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 368) (fun s => s.RIP = (π.pc code 368)) (shlR32Effect (π.pc code 368) 4 15 12) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.terminate (.br ⟨.local 187, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] 57⟩)))

@[cfg_block] noncomputable def b141 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 366) (shlR32Effect (π.pc code 366) 4 15 8) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 366) (fun s => s.RIP = (π.pc code 366)) (shlR32Effect (π.pc code 366) 4 15 8) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.terminate (.br ⟨.local 187, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] 57⟩)))

@[cfg_block] noncomputable def b140 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 364) (shlR32Effect (π.pc code 364) 4 15 4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 364) (fun s => s.RIP = (π.pc code 364)) (shlR32Effect (π.pc code 364) 4 15 4) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.terminate (.br ⟨.local 187, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55)] 57⟩)))

@[cfg_block] noncomputable def b139 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 357) (pxorXmmXmmEffect (π.pc code 357) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 357) (fun s => s.RIP = (π.pc code 357)) (pxorXmmXmmEffect (π.pc code 357) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.out (π.pc code 358) (pxorXmmXmmEffect (π.pc code 358) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 358) (fun s => s.RIP = (π.pc code 358)) (pxorXmmXmmEffect (π.pc code 358) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 59) (.out (π.pc code 359) (cvtsi2sdXmmR32Effect (π.pc code 359) 5 1 12) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .gpr 12, .mxcsr] []) (.reg (.mxcsr))) #v[55, 12, 39]
    (.letOp (n := 60) (.out (π.pc code 359) (cvtsi2sdXmmR32Effect (π.pc code 359) 5 1 12) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .gpr 12, .mxcsr] []) (.reg (.xmm 1))) #v[55, 12, 39]
    (.letOp (n := 61) (.exec (π.pc code 359) (FpMasked (fun s => s.RIP = (π.pc code 359))) (cvtsi2sdXmmR32Effect (π.pc code 359) 5 1 12) (Reg.operands [.xmm 1, .gpr 12, .mxcsr] [])) #v[55, 12, 39]
    (.letOp (n := 62) (.out (π.pc code 360) (mulsdXmmXmmEffect (π.pc code 360) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[60, 57, 59]
    (.letOp (n := 63) (.out (π.pc code 360) (mulsdXmmXmmEffect (π.pc code 360) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[60, 57, 59]
    (.letOp (n := 64) (.exec (π.pc code 360) (FpMasked (fun s => s.RIP = (π.pc code 360))) (mulsdXmmXmmEffect (π.pc code 360) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[60, 57, 59]
    (.letOp (n := 65) (.exec (π.pc code 361) (ForAllInputs (DataStorePre (π.pc code 361) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 361) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 361) 5 1 (.sib 4 none 0 .none)) (Reg.operands [.xmm 1, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 66) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 0)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 0))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 67) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 1)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 1))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 68) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 2)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 2))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 69) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 3)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 3))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 70) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 4)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 4))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 71) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 5)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 5))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 72) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 6)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 6))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 73) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fpr 7)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fpr 7))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 74) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.ftw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.ftw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 75) (.out (π.pc code 362) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.fsw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] []) (.reg (.fsw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.letOp (n := 76) (.exec (π.pc code 362) (X87Guard false (ForAllInputs (DataLoadPre (π.pc code 362) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 362) + BitVec.ofNat 64 3)) 8))) (fld64Effect (π.pc code 362) 3 (.sib 4 none 0 .none)) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 4] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 4]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 57), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 66), (41, 67), (42, 68), (43, 69), (44, 70), (45, 71), (46, 72), (47, 73), (48, 75), (50, 74), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b138 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 356)

@[cfg_block] noncomputable def b137 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 139, RegMap.args (entryMap (live 137)) 55⟩)

@[cfg_block] noncomputable def b136 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 352) (xorR32R32Effect (π.pc code 352) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 352) (fun s => s.RIP = (π.pc code 352)) (xorR32R32Effect (π.pc code 352) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 353) (movR64R64Effect (π.pc code 353) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 353) (fun s => s.RIP = (π.pc code 353)) (movR64R64Effect (π.pc code 353) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 354) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 355)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 354) (ForAllInputs (DataPushPre (π.pc code 354))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 355)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 355⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 137, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b135 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 350) (subR64Imm8Effect (π.pc code 350) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 350) (fun s => s.RIP = (π.pc code 350)) (subR64Imm8Effect (π.pc code 350) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 351) (ForAllInputs (DataStorePre (π.pc code 351) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 351) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 351) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 136, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b134 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 136, RegMap.args (entryMap (live 134)) 55⟩)

@[cfg_block] noncomputable def b133 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 347) (cmpM8Imm8Effect (π.pc code 347) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 347) (ForAllInputs (DataLoadPre (π.pc code 347) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s ((π.pc code 347) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 347) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 139, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 134, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b132 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 344) (subR64Imm8Effect (π.pc code 344) 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 344) (fun s => s.RIP = (π.pc code 344)) (subR64Imm8Effect (π.pc code 344) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 345) (ForAllInputs (DataStorePre (π.pc code 345) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 345) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 345) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 139, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b131 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 342) (testR32R32Effect (π.pc code 342) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 342) (fun s => s.RIP = (π.pc code 342)) (testR32R32Effect (π.pc code 342) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 197, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 132, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b130 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 339) (cmpM8Imm8Effect (π.pc code 339) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 339) (ForAllInputs (DataLoadPre (π.pc code 339) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5b)) s ((π.pc code 339) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 339) 5 (.sib 4 none 0 (.d8 0x5b)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 340) (movR64M64Effect (π.pc code 340) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 340) (ForAllInputs (DataLoadPre (π.pc code 340) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 340) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 340) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 135, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 131, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b129 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 338)

@[cfg_block] noncomputable def b128 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 187, RegMap.args (entryMap (live 128)) 55⟩)

@[cfg_block] noncomputable def b127 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 333) (shlR32Effect (π.pc code 333) 4 15 4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 333) (fun s => s.RIP = (π.pc code 333)) (shlR32Effect (π.pc code 333) 4 15 4) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 334) (leaR64Effect (π.pc code 334) 0 (.base 1 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 334) (fun s => s.RIP = (π.pc code 334)) (leaR64Effect (π.pc code 334) 0 (.base 1 (.d8 0x1))) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 335) (cmpR64Imm8Effect (π.pc code 335) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 335) (fun s => s.RIP = (π.pc code 335)) (cmpR64Imm8Effect (π.pc code 335) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 181, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55), (19, 59)] 62⟩ ⟨.local 128, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (14, 14), (15, 55), (19, 59)] 62⟩))))))))

@[cfg_block] noncomputable def b126 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 329) (testR32R32Effect (π.pc code 329) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 329) (fun s => s.RIP = (π.pc code 329)) (testR32R32Effect (π.pc code 329) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.letOp (n := 57) (.out (π.pc code 330) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 330) 4 9 1)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 9))) #v[9, 1, 55]
    (.letOp (n := 58) (.exec (π.pc code 330) (fun s => s.RIP = (π.pc code 330)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 330) 4 9 1)) (Reg.operands [.gpr 9, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[9, 1, 55]
    (.letOp (n := 59) (.out (π.pc code 331) (cmpR64Imm8Effect (π.pc code 331) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.out (π.pc code 331) (cmpR64Imm8Effect (π.pc code 331) 1 0x7) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 61) (.out (π.pc code 331) (cmpR64Imm8Effect (π.pc code 331) 1 0x7) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 331) (fun s => s.RIP = (π.pc code 331)) (cmpR64Imm8Effect (π.pc code 331) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 187, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61)] 64⟩ ⟨.local 127, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (9, 57), (10, 10), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61)] 64⟩))))))))))

@[cfg_block] noncomputable def b125 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 328)

@[cfg_block] noncomputable def b124 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 326) (ForAllInputs (DataLoadPre (π.pc code 326) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 326) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 326) 10 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (cutBlock (π.pc code 327))

@[cfg_block] noncomputable def b123 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 325)

@[cfg_block] noncomputable def b122 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 324)

@[cfg_block] noncomputable def b121 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 321) (movR32M32LowEffect (π.pc code 321) 6 (.sib 4 none 0 (.d8 0x5c))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 321) (ForAllInputs (DataLoadPre (π.pc code 321) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5c)) s ((π.pc code 321) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 321) 6 (.sib 4 none 0 (.d8 0x5c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 322) (testR32R32Effect (π.pc code 322) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 322) (fun s => s.RIP = (π.pc code 322)) (testR32R32Effect (π.pc code 322) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 110, RegMap.args [(1, 1), (3, 3), (4, 4), (6, 55), (10, 10), (15, 15), (19, 57)] 60⟩ ⟨.local 122, RegMap.args [(1, 1), (3, 3), (4, 4), (6, 55), (10, 10), (15, 15), (19, 57)] 60⟩))))))

@[cfg_block] noncomputable def b120 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 319) (testR32R32Effect (π.pc code 319) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 319) (fun s => s.RIP = (π.pc code 319)) (testR32R32Effect (π.pc code 319) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 110, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩ ⟨.local 121, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b119 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 318)

@[cfg_block] noncomputable def b118 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 316) (cmpR64Imm8Effect (π.pc code 316) 1 0x10) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 316) (cmpR64Imm8Effect (π.pc code 316) 1 0x10) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 57) (.out (π.pc code 316) (cmpR64Imm8Effect (π.pc code 316) 1 0x10) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 316) (fun s => s.RIP = (π.pc code 316)) (cmpR64Imm8Effect (π.pc code 316) 1 0x10) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 120, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 119, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b117 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 313) (fun s => s.RIP = (π.pc code 313)) (movR64R64Effect (π.pc code 313) 9 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 56) (.out (π.pc code 314) (movR32Imm32Effect (π.pc code 314) 6 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 314) (fun s => s.RIP = (π.pc code 314)) (movR32Imm32Effect (π.pc code 314) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 111, RegMap.args [(1, 1), (3, 3), (4, 4), (10, 56), (15, 15)] 58⟩))))

@[cfg_block] noncomputable def b116 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 311) (testR32R32Effect (π.pc code 311) 3 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[10, 10]
    (.letOp (n := 56) (.exec (π.pc code 311) (fun s => s.RIP = (π.pc code 311)) (testR32R32Effect (π.pc code 311) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 178, RegMap.args [(1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩ ⟨.local 117, RegMap.args [(1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b115 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 309) (cmpR32Imm8Effect (π.pc code 309) 3 0 0x2e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 309) (fun s => s.RIP = (π.pc code 309)) (cmpR32Imm8Effect (π.pc code 309) 3 0 0x2e) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 125, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩ ⟨.local 116, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b114 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 304) (movR32R32Effect (π.pc code 304) 2 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 304) (fun s => s.RIP = (π.pc code 304)) (movR32R32Effect (π.pc code 304) 2 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 305) (orR32Imm8Effect (π.pc code 305) 3 7 0x20) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 305) (fun s => s.RIP = (π.pc code 305)) (orR32Imm8Effect (π.pc code 305) 3 7 0x20) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 306) (leaR32Effect (π.pc code 306) 4 11 (.base 7 (.d8 0x9f))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 7] []) (.reg (.gpr 11))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 306) (fun s => s.RIP = (π.pc code 306)) (leaR32Effect (π.pc code 306) 4 11 (.base 7 (.d8 0x9f))) (Reg.operands [.gpr 7] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 307) (cmpR32Imm8Effect (π.pc code 307) 4 11 0x5) (EffectPart.reads (.flag .CF) [.gpr 11] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 307) (cmpR32Imm8Effect (π.pc code 307) 4 11 0x5) (EffectPart.reads (.flag .ZF) [.gpr 11] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 307) (fun s => s.RIP = (π.pc code 307)) (cmpR32Imm8Effect (π.pc code 307) 4 11 0x5) (Reg.operands [.gpr 11] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 106, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (11, 59), (15, 15), (16, 61), (19, 62)] 65⟩ ⟨.local 115, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 57), (10, 10), (11, 59), (15, 15), (16, 61), (19, 62)] 65⟩)))))))))))

@[cfg_block] noncomputable def b113 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 301) (leaR32Effect (π.pc code 301) 3 2 (.base 0 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 301) (fun s => s.RIP = (π.pc code 301)) (leaR32Effect (π.pc code 301) 3 2 (.base 0 (.d8 0xd0))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 302) (cmpR32Imm8Effect (π.pc code 302) 3 2 0x9) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 302) (cmpR32Imm8Effect (π.pc code 302) 3 2 0x9) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 302) (fun s => s.RIP = (π.pc code 302)) (cmpR32Imm8Effect (π.pc code 302) 3 2 0x9) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 108, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15), (16, 57), (19, 58)] 61⟩ ⟨.local 114, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15), (16, 57), (19, 58)] 61⟩)))))))

@[cfg_block] noncomputable def b112 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 298) (leaR64Effect (π.pc code 298) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 298) (fun s => s.RIP = (π.pc code 298)) (leaR64Effect (π.pc code 298) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 299) (ForAllInputs (DataStorePre (π.pc code 299) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 299) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 299) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 300) (movzxR32M8Effect (π.pc code 300) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 300) (ForAllInputs (DataLoadPre (π.pc code 300) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 300) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 300) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 113, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (10, 10), (15, 15)] 60⟩))))))

@[cfg_block] noncomputable def b111 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 295) (movR64M64Effect (π.pc code 295) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 295) (ForAllInputs (DataLoadPre (π.pc code 295) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 295) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 295) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 296) (cmpR64M64Effect (π.pc code 296) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 296) (ForAllInputs (DataLoadPre (π.pc code 296) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 296) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 296) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 123, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] 60⟩ ⟨.local 112, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (10, 10), (15, 15), (19, 57)] 60⟩))))))

@[cfg_block] noncomputable def b110 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 293) (addR64Imm8Effect (π.pc code 293) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 293) (fun s => s.RIP = (π.pc code 293)) (addR64Imm8Effect (π.pc code 293) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (movR32Imm32Effect (π.pc code 294) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 111, RegMap.args [(1, 55), (3, 3), (4, 4), (10, 10), (15, 15)] 58⟩))))

@[cfg_block] noncomputable def b109 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 291) (shlR32Effect (π.pc code 291) 4 15 4) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (shlR32Effect (π.pc code 291) 4 15 4) (Reg.operands [.gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 292) (leaR32Effect (π.pc code 292) 4 15 (.sib 2 (some 15) 0 .none)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 2, .gpr 15] []) (.reg (.gpr 15))) #v[2, 55]
    (.letOp (n := 58) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (leaR32Effect (π.pc code 292) 4 15 (.sib 2 (some 15) 0 .none)) (Reg.operands [.gpr 2, .gpr 15] [])) #v[2, 55]
    (.terminate (.br ⟨.local 110, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 57)] 59⟩)))))

@[cfg_block] noncomputable def b108 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 289) (cmpR64Imm8Effect (π.pc code 289) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 289) (cmpR64Imm8Effect (π.pc code 289) 1 0x7) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 57) (.out (π.pc code 289) (cmpR64Imm8Effect (π.pc code 289) 1 0x7) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (cmpR64Imm8Effect (π.pc code 289) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 118, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩ ⟨.local 109, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (10, 10), (15, 15), (19, 55), (20, 56), (21, 57)] 60⟩))))))

@[cfg_block] noncomputable def b107 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 286) (subR32Imm8Effect (π.pc code 286) 3 7 0x57) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 286) (fun s => s.RIP = (π.pc code 286)) (subR32Imm8Effect (π.pc code 286) 3 7 0x57) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 287) (cmpR32Imm8Effect (π.pc code 287) 3 0 0x39) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.out (π.pc code 287) (cmpR32Imm8Effect (π.pc code 287) 3 0 0x39) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[0]
    (.letOp (n := 59) (.out (π.pc code 287) (cmpR32Imm8Effect (π.pc code 287) 3 0 0x39) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 287) (fun s => s.RIP = (π.pc code 287)) (cmpR32Imm8Effect (π.pc code 287) 3 0 0x39) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 288) (atFlags (condHolds 15) (cmovR32R32Effect (π.pc code 288) 3 2 7)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 2))) #v[2, 55, 57, 58, 59]
    (.letOp (n := 62) (.exec (π.pc code 288) (fun s => s.RIP = (π.pc code 288)) (atFlags (condHolds 15) (cmovR32R32Effect (π.pc code 288) 3 2 7)) (Reg.operands [.gpr 2, .gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[2, 55, 57, 58, 59]
    (.terminate (.br ⟨.local 108, RegMap.args [(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (7, 55), (10, 10), (15, 15), (19, 57), (20, 58), (21, 59)] 63⟩)))))))))

@[cfg_block] noncomputable def b106 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 284) (cmpR32Imm8Effect (π.pc code 284) 3 0 0x2e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 284) (fun s => s.RIP = (π.pc code 284)) (cmpR32Imm8Effect (π.pc code 284) 3 0 0x2e) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 116, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (10, 10), (15, 15), (19, 55)] 58⟩ ⟨.local 107, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (10, 10), (15, 15), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b105 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 282) (fun s => s.RIP = (π.pc code 282)) (movR32Imm32Effect (π.pc code 282) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 93, RegMap.args [] 56⟩))

@[cfg_block] noncomputable def b104 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 278) (leaR64Effect (π.pc code 278) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 278) (fun s => s.RIP = (π.pc code 278)) (leaR64Effect (π.pc code 278) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 279) (ForAllInputs (DataStorePre (π.pc code 279) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 279) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 279) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 280) (movzxR32M8Effect (π.pc code 280) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 280) (ForAllInputs (DataLoadPre (π.pc code 280) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 280) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 280) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 101, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b103 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 275) (movR64M64Effect (π.pc code 275) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 275) (ForAllInputs (DataLoadPre (π.pc code 275) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 275) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 275) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 276) (cmpR64M64Effect (π.pc code 276) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 276) (ForAllInputs (DataLoadPre (π.pc code 276) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 276) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 276) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 99, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 104, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b102 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 273) (cmpR32Imm8Effect (π.pc code 273) 3 0 0x30) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (cmpR32Imm8Effect (π.pc code 273) 3 0 0x30) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 105, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 103, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b101 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 271) (subR64Imm8Effect (π.pc code 271) 9 0x1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 271) (fun s => s.RIP = (π.pc code 271)) (subR64Imm8Effect (π.pc code 271) 9 0x1) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 272) (movR32Imm32Effect (π.pc code 272) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 272) (fun s => s.RIP = (π.pc code 272)) (movR32Imm32Effect (π.pc code 272) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 102, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b100 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 270) (movR64M64Effect (π.pc code 270) 9 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 270) (ForAllInputs (DataLoadPre (π.pc code 270) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 270) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 270) 9 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 101, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b99 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 267) (movR64R64Effect (π.pc code 267) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (movR64R64Effect (π.pc code 267) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 268) (ForAllInputs (DataStorePre (π.pc code 268) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 268) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 268) 9 (.sib 4 none 0 .none)) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 58) (.out (π.pc code 269) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 270)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 269) (ForAllInputs (DataPushPre (π.pc code 269))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 270)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 270⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 100, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b98 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 265) (movR32M32LowEffect (π.pc code 265) 6 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 265) (ForAllInputs (DataLoadPre (π.pc code 265) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 265) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 265) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 96, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b97 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 262) (movR64R64Effect (π.pc code 262) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (movR64R64Effect (π.pc code 262) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 263) (ForAllInputs (DataStorePre (π.pc code 263) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 263) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 263) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 58) (.out (π.pc code 264) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 265)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 264) (ForAllInputs (DataPushPre (π.pc code 264))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 265)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 265⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 98, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b96 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 260) (xorR32R32Effect (π.pc code 260) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (xorR32R32Effect (π.pc code 260) 3 9 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 102, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b95 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 257) (leaR64Effect (π.pc code 257) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 257) (fun s => s.RIP = (π.pc code 257)) (leaR64Effect (π.pc code 257) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 258) (ForAllInputs (DataStorePre (π.pc code 258) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 258) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 258) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 259) (movzxR32M8Effect (π.pc code 259) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 259) (ForAllInputs (DataLoadPre (π.pc code 259) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 259) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 259) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 96, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b94 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 254) (movR64M64Effect (π.pc code 254) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 254) (ForAllInputs (DataLoadPre (π.pc code 254) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 254) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 254) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 255) (cmpR64M64Effect (π.pc code 255) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 255) (ForAllInputs (DataLoadPre (π.pc code 255) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 255) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 255) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 97, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 95, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b93 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 253)

@[cfg_block] noncomputable def b92 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 249) (xorR32R32Effect (π.pc code 249) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 249) (fun s => s.RIP = (π.pc code 249)) (xorR32R32Effect (π.pc code 249) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 250) (xorR32R32Effect (π.pc code 250) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 250) (fun s => s.RIP = (π.pc code 250)) (xorR32R32Effect (π.pc code 250) 3 10 10) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 251) (cmpR32Imm8Effect (π.pc code 251) 3 0 0x2e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 251) (fun s => s.RIP = (π.pc code 251)) (cmpR32Imm8Effect (π.pc code 251) 3 0 0x2e) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 94, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 93, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b91 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 245) (leaR64Effect (π.pc code 245) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 245) (fun s => s.RIP = (π.pc code 245)) (leaR64Effect (π.pc code 245) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 246) (ForAllInputs (DataStorePre (π.pc code 246) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 246) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 246) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 247) (movzxR32M8Effect (π.pc code 247) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 247) (ForAllInputs (DataLoadPre (π.pc code 247) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 247) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 247) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 88, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b90 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 242) (movR64M64Effect (π.pc code 242) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 242) (ForAllInputs (DataLoadPre (π.pc code 242) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 242) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 242) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 243) (cmpR64M64Effect (π.pc code 243) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 243) (ForAllInputs (DataLoadPre (π.pc code 243) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 243) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 243) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 87, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 91, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b89 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 240) (cmpR32Imm8Effect (π.pc code 240) 3 0 0x30) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (cmpR32Imm8Effect (π.pc code 240) 3 0 0x30) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 92, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 90, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b88 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 239) (movR32Imm32Effect (π.pc code 239) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (movR32Imm32Effect (π.pc code 239) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 89, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b87 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 237) (movR64R64Effect (π.pc code 237) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (movR64R64Effect (π.pc code 237) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 238) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 239)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 238) (ForAllInputs (DataPushPre (π.pc code 238))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 239)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 239⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 88, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b86 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 84, RegMap.args (entryMap (live 86)) 55⟩)

@[cfg_block] noncomputable def b85 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 234) (movR64R64Effect (π.pc code 234) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (movR64R64Effect (π.pc code 234) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 235) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 236)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 235) (ForAllInputs (DataPushPre (π.pc code 235))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 236)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 236⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 86, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b84 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 232) (xorR32R32Effect (π.pc code 232) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 232) (fun s => s.RIP = (π.pc code 232)) (xorR32R32Effect (π.pc code 232) 2 6 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 89, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b83 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 229) (leaR64Effect (π.pc code 229) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 229) (fun s => s.RIP = (π.pc code 229)) (leaR64Effect (π.pc code 229) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 230) (ForAllInputs (DataStorePre (π.pc code 230) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 230) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 230) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 231) (movzxR32M8Effect (π.pc code 231) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 231) (ForAllInputs (DataLoadPre (π.pc code 231) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 231) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 231) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 84, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b82 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 226) (movR64M64Effect (π.pc code 226) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 226) (ForAllInputs (DataLoadPre (π.pc code 226) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 226) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 226) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 227) (cmpR64M64Effect (π.pc code 227) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 227) (ForAllInputs (DataLoadPre (π.pc code 227) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 227) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 227) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 85, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 83, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b81 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 224) (movR32M32LowEffect (π.pc code 224) 6 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 224) (ForAllInputs (DataLoadPre (π.pc code 224) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 224) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 224) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 201, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b80 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 221) (movR64R64Effect (π.pc code 221) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (movR64R64Effect (π.pc code 221) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 222) (ForAllInputs (DataStorePre (π.pc code 222) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 222) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 222) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 58) (.out (π.pc code 223) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 224)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 223) (ForAllInputs (DataPushPre (π.pc code 223))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 224)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 224⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 81, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b79 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 66, RegMap.args (entryMap (live 79)) 55⟩)

@[cfg_block] noncomputable def b78 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 218) (testR64R64Effect (π.pc code 218) 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.exec (π.pc code 218) (fun s => s.RIP = (π.pc code 218)) (testR64R64Effect (π.pc code 218) 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 77, RegMap.args [(3, 3), (12, 12), (19, 55)] 58⟩ ⟨.local 79, RegMap.args [(3, 3), (12, 12), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b77 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 215) (ForAllInputs (DataRmwPre (π.pc code 215) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 215) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 215) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 56) (.out (π.pc code 216) (subR64Imm8Effect (π.pc code 216) 12 0x2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (subR64Imm8Effect (π.pc code 216) 12 0x2) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 217) (ForAllInputs (DataRmwPre (π.pc code 217) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 217) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 217) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 78, RegMap.args [(3, 3), (12, 56)] 59⟩)))))

@[cfg_block] noncomputable def b76 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 226, RegMap.args (entryMap (live 76)) 55⟩)

@[cfg_block] noncomputable def b75 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 212) (testR32R32Effect (π.pc code 212) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (testR32R32Effect (π.pc code 212) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 66, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 76, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b74 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 209) (ForAllInputs (DataRmwPre (π.pc code 209) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 209) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 209) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 56) (.out (π.pc code 210) (subR64Imm8Effect (π.pc code 210) 12 0x1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (subR64Imm8Effect (π.pc code 210) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 78, RegMap.args [(3, 3), (12, 56)] 58⟩))))

@[cfg_block] noncomputable def b73 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 207) (testR8Imm8Effect (π.pc code 207) 12 0x1) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (testR8Imm8Effect (π.pc code 207) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 78, RegMap.args [(3, 3), (12, 12), (19, 55)] 58⟩ ⟨.local 74, RegMap.args [(3, 3), (12, 12), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b72 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 204) (ForAllInputs (DataRmwPre (π.pc code 204) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 204) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 204) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 56) (.out (π.pc code 205) (testR32R32Effect (π.pc code 205) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 57) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (testR32R32Effect (π.pc code 205) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 226, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 73, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 202) (cmpMImm8Effect (π.pc code 202) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 202) (ForAllInputs (DataLoadPre (π.pc code 202) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 202) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 202) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 72, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 200) (cmpR32Imm8Effect (π.pc code 200) 3 0 0x29) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (cmpR32Imm8Effect (π.pc code 200) 3 0 0x29) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 66, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 71, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 198) (cmpR32Imm8Effect (π.pc code 198) 3 0 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 198) (cmpR32Imm8Effect (π.pc code 198) 3 0 0x2f) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[0]
    (.letOp (n := 57) (.out (π.pc code 198) (cmpR32Imm8Effect (π.pc code 198) 3 0 0x2f) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (cmpR32Imm8Effect (π.pc code 198) 3 0 0x2f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 220, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b68 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 217, RegMap.args (entryMap (live 68)) 55⟩)

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 195) (movR64R64Effect (π.pc code 195) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (movR64R64Effect (π.pc code 195) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 196) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 197)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 196) (ForAllInputs (DataPushPre (π.pc code 196))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 197)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 197⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 68, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 194)

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 193) (ForAllInputs (DataRmwPre (π.pc code 193) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 193) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 193) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 66, RegMap.args [(3, 3)] 56⟩))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 191) (cmpMImm8Effect (π.pc code 191) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 191) (ForAllInputs (DataLoadPre (π.pc code 191) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 191) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 191) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 66, RegMap.args [(3, 3), (20, 55)] 58⟩ ⟨.local 65, RegMap.args [(3, 3), (20, 55)] 58⟩))))

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 188) (cmpR32Imm8Effect (π.pc code 188) 3 0 0x28) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (cmpR32Imm8Effect (π.pc code 188) 3 0 0x28) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 189) (atFlags (condHolds 5) (setccR8Effect (π.pc code 189) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 189) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[0, 55]
    (.terminate (.br ⟨.local 214, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 186) (movR64R64Effect (π.pc code 186) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (movR64R64Effect (π.pc code 186) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 187) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 188)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 187) (ForAllInputs (DataPushPre (π.pc code 187))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 188)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 188⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 63, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b61 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 211, RegMap.args (entryMap (live 61)) 55⟩)

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 183) (movR64R64Effect (π.pc code 183) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (movR64R64Effect (π.pc code 183) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 184) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 185)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 184) (ForAllInputs (DataPushPre (π.pc code 184))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 185)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 185⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 61, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b59 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 208, RegMap.args (entryMap (live 59)) 55⟩)

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 180) (movR64R64Effect (π.pc code 180) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (movR64R64Effect (π.pc code 180) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 181) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 182)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 181) (ForAllInputs (DataPushPre (π.pc code 181))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 182)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 182⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 59, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 177) (subR64Imm8Effect (π.pc code 177) 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (subR64Imm8Effect (π.pc code 177) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 178) (ForAllInputs (DataStorePre (π.pc code 178) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 178) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 178) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 30, RegMap.args [(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] 58⟩))))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 174) (subR64Imm8Effect (π.pc code 174) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (subR64Imm8Effect (π.pc code 174) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 175) (ForAllInputs (DataStorePre (π.pc code 175) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 175) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 175) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 30, RegMap.args [(0, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] 58⟩))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 168) (leaR64Effect (π.pc code 168) 2 (.base 0 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (leaR64Effect (π.pc code 168) 2 (.base 0 (.d8 0xfc))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 169) (subR64Imm8Effect (π.pc code 169) 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (subR64Imm8Effect (π.pc code 169) 0 0x3) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 170) (cmpR64Imm8Effect (π.pc code 170) 1 0x4) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 170) (fun s => s.RIP = (π.pc code 170)) (cmpR64Imm8Effect (π.pc code 170) 1 0x4) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 61) (.out (π.pc code 171) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 171) 4 0 2)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[57, 55, 59]
    (.letOp (n := 62) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (atFlags (condHolds 5) (cmovR64R64Effect (π.pc code 171) 4 0 2)) (Reg.operands [.gpr 0, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[57, 55, 59]
    (.letOp (n := 63) (.exec (π.pc code 172) (ForAllInputs (DataStorePre (π.pc code 172) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 172) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 172) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[61, 3]
    (.terminate (.br ⟨.local 30, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (12, 12), (19, 59), (23, 23), (39, 39)] 64⟩))))))))))

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 165) (leaR64Effect (π.pc code 165) 1 (.base 2 (.d8 0xfe))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (leaR64Effect (π.pc code 165) 1 (.base 2 (.d8 0xfe))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 166) (cmpR64Imm8Effect (π.pc code 166) 2 0x5) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (cmpR64Imm8Effect (π.pc code 166) 2 0x5) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 57, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (12, 12), (19, 57), (23, 23), (39, 39)] 60⟩ ⟨.local 55, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (12, 12), (19, 57), (23, 23), (39, 39)] 60⟩))))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 161) (ForAllInputs (DataRmwPre (π.pc code 161) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 161) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 161) 5 64 (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 56) (.out (π.pc code 162) (movR64M64Effect (π.pc code 162) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 162) (ForAllInputs (DataLoadPre (π.pc code 162) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 162) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 162) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.out (π.pc code 163) (cmpR64Imm8Effect (π.pc code 163) 2 0x4) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (cmpR64Imm8Effect (π.pc code 163) 2 0x4) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 56, RegMap.args [(0, 56), (2, 2), (3, 3), (4, 4), (12, 12), (19, 58), (23, 23), (39, 39)] 61⟩ ⟨.local 54, RegMap.args [(0, 56), (2, 2), (3, 3), (4, 4), (12, 12), (19, 58), (23, 23), (39, 39)] 61⟩)))))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 159) (cmpMImm8Effect (π.pc code 159) 8 64 (.base 3 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 3] []) (.flag .SF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 159) (ForAllInputs (DataLoadPre (π.pc code 159) (fun s => AddrMode.addr (.base 3 (.d32 0xc0)) s ((π.pc code 159) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 159) 8 64 (.base 3 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 30, RegMap.args [(2, 2), (3, 3), (4, 4), (12, 12), (20, 55), (23, 23), (39, 39)] 58⟩ ⟨.local 53, RegMap.args [(2, 2), (3, 3), (4, 4), (12, 12), (20, 55), (23, 23), (39, 39)] 58⟩))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 158) (movR32Imm32Effect (π.pc code 158) 5 2 0x4) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (movR32Imm32Effect (π.pc code 158) 5 2 0x4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 52, RegMap.args [(2, 55), (3, 3), (4, 4), (12, 12), (23, 23), (39, 39)] 57⟩)))

@[cfg_block] noncomputable def b50 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 29, RegMap.args (entryMap (live 50)) 55⟩)

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 155) (movR64R64Effect (π.pc code 155) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (movR64R64Effect (π.pc code 155) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 156) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 157)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 156) (ForAllInputs (DataPushPre (π.pc code 156))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 157)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 157⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 50, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b48 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 26, RegMap.args (entryMap (live 48)) 55⟩)

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 152) (movR64R64Effect (π.pc code 152) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (movR64R64Effect (π.pc code 152) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 153) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 154)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 153) (ForAllInputs (DataPushPre (π.pc code 153))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 154)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 154⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 48, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b46 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 23, RegMap.args (entryMap (live 46)) 55⟩)

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 149) (movR64R64Effect (π.pc code 149) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (movR64R64Effect (π.pc code 149) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 150) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 151)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 150) (ForAllInputs (DataPushPre (π.pc code 150))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 151)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 151⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 46, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b44 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 20, RegMap.args (entryMap (live 44)) 55⟩)

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 146) (movR64R64Effect (π.pc code 146) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (movR64R64Effect (π.pc code 146) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 147) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 148)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 147) (ForAllInputs (DataPushPre (π.pc code 147))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 148)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 148⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 44, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b42 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 17, RegMap.args (entryMap (live 42)) 55⟩)

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 143) (movR64R64Effect (π.pc code 143) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (movR64R64Effect (π.pc code 143) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 144) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 145)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 144) (ForAllInputs (DataPushPre (π.pc code 144))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 145)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 145⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 42, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 141) (movR32R32Effect (π.pc code 141) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (movR32R32Effect (π.pc code 141) 2 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 139) (movR64R64Effect (π.pc code 139) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (movR64R64Effect (π.pc code 139) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 140) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 141)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 140) (ForAllInputs (DataPushPre (π.pc code 140))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 141)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 141⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 40, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 137) (movR32R32Effect (π.pc code 137) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (movR32R32Effect (π.pc code 137) 2 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 135) (movR64R64Effect (π.pc code 135) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (movR64R64Effect (π.pc code 135) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 136) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 137)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 136) (ForAllInputs (DataPushPre (π.pc code 136))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 137)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 137⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 38, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 133) (movR32R32Effect (π.pc code 133) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (movR32R32Effect (π.pc code 133) 2 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 131) (movR64R64Effect (π.pc code 131) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (movR64R64Effect (π.pc code 131) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 132) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 133)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 132) (ForAllInputs (DataPushPre (π.pc code 132))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 133)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 133⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 36, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b34 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 2, RegMap.args (entryMap (live 34)) 55⟩)

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 126) (movR32R32Effect (π.pc code 126) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movR32R32Effect (π.pc code 126) 2 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 127) (leaR32Effect (π.pc code 127) 3 0 (.base 0 (.d8 0xf7))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (leaR32Effect (π.pc code 127) 3 0 (.base 0 (.d8 0xf7))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 128) (cmpR32Imm8Effect (π.pc code 128) 3 0 0x4) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 128) (cmpR32Imm8Effect (π.pc code 128) 3 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (cmpR32Imm8Effect (π.pc code 128) 3 0 0x4) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 4, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 34, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 124) (movR64R64Effect (π.pc code 124) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (movR64R64Effect (π.pc code 124) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 125) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 126)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 125) (ForAllInputs (DataPushPre (π.pc code 125))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 126)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 126⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 33, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (addR64Imm8Effect (π.pc code 116) 4 0x68) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (addR64Imm8Effect (π.pc code 116) 4 0x68) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 117) (popR64Effect (π.pc code 117) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 117) (popR64Effect (π.pc code 117) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 117) (ForAllInputs (DataPopPre (π.pc code 117))) (popR64Effect (π.pc code 117) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 118) (popR64Effect (π.pc code 118) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 118) (popR64Effect (π.pc code 118) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 118) (ForAllInputs (DataPopPre (π.pc code 118))) (popR64Effect (π.pc code 118) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 119) (popR64Effect (π.pc code 119) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 119) (popR64Effect (π.pc code 119) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 119) (ForAllInputs (DataPopPre (π.pc code 119))) (popR64Effect (π.pc code 119) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 120) (popR64Effect (π.pc code 120) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 120) (popR64Effect (π.pc code 120) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 120) (ForAllInputs (DataPopPre (π.pc code 120))) (popR64Effect (π.pc code 120) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 121) (popR64Effect (π.pc code 121) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 121) (popR64Effect (π.pc code 121) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 121) (ForAllInputs (DataPopPre (π.pc code 121))) (popR64Effect (π.pc code 121) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 122) (popR64Effect (π.pc code 122) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 122) (popR64Effect (π.pc code 122) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 122) (ForAllInputs (DataPopPre (π.pc code 122))) (popR64Effect (π.pc code 122) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 123) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 123) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 123) (ForAllInputs (DataRetPre (π.pc code 123))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (pxorXmmXmmEffect (π.pc code 111) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (pxorXmmXmmEffect (π.pc code 111) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 112) (cvtsi2ssXmmR32Effect (π.pc code 112) 5 0 12) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .gpr 12, .mxcsr] []) (.reg (.mxcsr))) #v[55, 12, 39]
    (.letOp (n := 58) (.out (π.pc code 112) (cvtsi2ssXmmR32Effect (π.pc code 112) 5 0 12) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .gpr 12, .mxcsr] []) (.reg (.xmm 0))) #v[55, 12, 39]
    (.letOp (n := 59) (.exec (π.pc code 112) (FpMasked (fun s => s.RIP = (π.pc code 112))) (cvtsi2ssXmmR32Effect (π.pc code 112) 5 0 12) (Reg.operands [.xmm 0, .gpr 12, .mxcsr] [])) #v[55, 12, 39]
    (.letOp (n := 60) (.out (π.pc code 113) (mulssXmmM32Effect (π.pc code 113) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[58, 57]
    (.letOp (n := 61) (.exec (π.pc code 113) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 113) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 113) + BitVec.ofNat 64 8)) 4))) (mulssXmmM32Effect (π.pc code 113) 8 0 (.rip (π.rel32 code 2))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[58, 57]
    (.letOp (n := 62) (.exec (π.pc code 114) (ForAllInputs (DataStorePre (π.pc code 114) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 114) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 114) 5 0 (.sib 4 none 0 .none)) (Reg.operands [.xmm 0, .gpr 4] [])) #v[60, 4]
    (cutBlock (π.pc code 115)))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (orR32Imm8Effect (π.pc code 108) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (orR32Imm8Effect (π.pc code 108) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 109) (cmpR32Imm8Effect (π.pc code 109) 3 0 0x79) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (cmpR32Imm8Effect (π.pc code 109) 3 0 0x79) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 221, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 30, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 105) (leaR64Effect (π.pc code 105) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (leaR64Effect (π.pc code 105) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 106) (ForAllInputs (DataStorePre (π.pc code 106) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 106) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 106) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 107) (movzxR32M8Effect (π.pc code 107) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 107) (ForAllInputs (DataLoadPre (π.pc code 107) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 107) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 107) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR64M64Effect (π.pc code 102) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 102) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 102) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 103) (cmpR64M64Effect (π.pc code 103) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 103) (ForAllInputs (DataLoadPre (π.pc code 103) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 103) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 103) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 49, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 28, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 99) (orR32Imm8Effect (π.pc code 99) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (orR32Imm8Effect (π.pc code 99) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 100) (cmpR32Imm8Effect (π.pc code 100) 3 0 0x74) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (cmpR32Imm8Effect (π.pc code 100) 3 0 0x74) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 232, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 27, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (leaR64Effect (π.pc code 96) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (leaR64Effect (π.pc code 96) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 97) (ForAllInputs (DataStorePre (π.pc code 97) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 97) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 97) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 98) (movzxR32M8Effect (π.pc code 98) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 98) (ForAllInputs (DataLoadPre (π.pc code 98) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 98) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 98) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 26, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (movR64M64Effect (π.pc code 93) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 93) (ForAllInputs (DataLoadPre (π.pc code 93) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 93) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 93) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 94) (cmpR64M64Effect (π.pc code 94) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 94) (ForAllInputs (DataLoadPre (π.pc code 94) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 94) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 94) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 47, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 25, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 90) (orR32Imm8Effect (π.pc code 90) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (orR32Imm8Effect (π.pc code 90) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 91) (cmpR32Imm8Effect (π.pc code 91) 3 0 0x69) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (cmpR32Imm8Effect (π.pc code 91) 3 0 0x69) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 230, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 24, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 87) (leaR64Effect (π.pc code 87) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (leaR64Effect (π.pc code 87) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 88) (ForAllInputs (DataStorePre (π.pc code 88) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 88) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 88) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 89) (movzxR32M8Effect (π.pc code 89) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 89) (ForAllInputs (DataLoadPre (π.pc code 89) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 89) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 89) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (movR64M64Effect (π.pc code 84) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 84) (ForAllInputs (DataLoadPre (π.pc code 84) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 84) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 84) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 85) (cmpR64M64Effect (π.pc code 85) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 85) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 85) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 45, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 22, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (orR32Imm8Effect (π.pc code 81) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (orR32Imm8Effect (π.pc code 81) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 82) (cmpR32Imm8Effect (π.pc code 82) 3 0 0x6e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (cmpR32Imm8Effect (π.pc code 82) 3 0 0x6e) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 223, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 21, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 78) (leaR64Effect (π.pc code 78) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (leaR64Effect (π.pc code 78) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 79) (ForAllInputs (DataStorePre (π.pc code 79) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 79) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 79) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 80) (movzxR32M8Effect (π.pc code 80) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 80) (ForAllInputs (DataLoadPre (π.pc code 80) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 80) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 80) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (movR64M64Effect (π.pc code 75) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 75) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 75) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 76) (cmpR64M64Effect (π.pc code 76) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 76) (ForAllInputs (DataLoadPre (π.pc code 76) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 76) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 76) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 43, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 19, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (orR32Imm8Effect (π.pc code 72) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (orR32Imm8Effect (π.pc code 72) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 73) (cmpR32Imm8Effect (π.pc code 73) 3 0 0x69) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (cmpR32Imm8Effect (π.pc code 73) 3 0 0x69) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 234, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 18, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (leaR64Effect (π.pc code 69) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (leaR64Effect (π.pc code 69) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 70) (ForAllInputs (DataStorePre (π.pc code 70) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 70) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 70) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 71) (movzxR32M8Effect (π.pc code 71) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 71) (ForAllInputs (DataLoadPre (π.pc code 71) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 71) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 71) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (movR64M64Effect (π.pc code 66) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 66) (ForAllInputs (DataLoadPre (π.pc code 66) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 66) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 66) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 67) (cmpR64M64Effect (π.pc code 67) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 67) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 67) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 41, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 16, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 63) (orR32Imm8Effect (π.pc code 63) 3 6 0x20) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (orR32Imm8Effect (π.pc code 63) 3 6 0x20) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 64) (cmpR32Imm8Effect (π.pc code 64) 3 6 0x66) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (cmpR32Imm8Effect (π.pc code 64) 3 6 0x66) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 224, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 60) (leaR64Effect (π.pc code 60) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (leaR64Effect (π.pc code 60) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 61) (ForAllInputs (DataStorePre (π.pc code 61) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 61) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 61) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 62) (movzxR32M8Effect (π.pc code 62) 3 6 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 62) (ForAllInputs (DataLoadPre (π.pc code 62) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 62) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 62) 3 6 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (movR64M64Effect (π.pc code 57) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 57) (ForAllInputs (DataLoadPre (π.pc code 57) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 57) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 57) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 58) (cmpR64M64Effect (π.pc code 58) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 58) (ForAllInputs (DataLoadPre (π.pc code 58) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 58) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 58) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 39, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 13, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 54) (orR32Imm8Effect (π.pc code 54) 3 6 0x20) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (orR32Imm8Effect (π.pc code 54) 3 6 0x20) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 55) (cmpR32Imm8Effect (π.pc code 55) 3 6 0x6e) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (cmpR32Imm8Effect (π.pc code 55) 3 6 0x6e) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 224, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (leaR64Effect (π.pc code 51) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (leaR64Effect (π.pc code 51) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 52) (ForAllInputs (DataStorePre (π.pc code 52) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 52) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 52) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 53) (movzxR32M8Effect (π.pc code 53) 3 6 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 53) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 53) 3 6 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 48) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 49) (cmpR64M64Effect (π.pc code 49) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 49) (ForAllInputs (DataLoadPre (π.pc code 49) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 49) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 49) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 37, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 10, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movR32R32Effect (π.pc code 44) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR32R32Effect (π.pc code 44) 2 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 45) (orR32Imm8Effect (π.pc code 45) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (orR32Imm8Effect (π.pc code 45) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 46) (cmpR32Imm8Effect (π.pc code 46) 3 0 0x69) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (cmpR32Imm8Effect (π.pc code 46) 3 0 0x69) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 205, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 9, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (leaR64Effect (π.pc code 41) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (leaR64Effect (π.pc code 41) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 42) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 42) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 43) (movzxR32M8Effect (π.pc code 43) 3 6 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 43) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 43) 3 6 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (xorR32R32Effect (π.pc code 33) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (xorR32R32Effect (π.pc code 33) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 34) (cmpR32Imm8Effect (π.pc code 34) 3 6 0x2d) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (cmpR32Imm8Effect (π.pc code 34) 3 6 0x2d) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 35) (atFlags (condHolds 4) (setccR8Effect (π.pc code 35) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 35) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[55, 57]
    (.letOp (n := 61) (.out (π.pc code 36) (addR32R32Effect (π.pc code 36) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[59, 59]
    (.letOp (n := 62) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (addR32R32Effect (π.pc code 36) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[59, 59]
    (.letOp (n := 63) (.out (π.pc code 37) (subR32R32Effect (π.pc code 37) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0] []) (.reg (.gpr 12))) #v[12, 61]
    (.letOp (n := 64) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (subR32R32Effect (π.pc code 37) 3 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 61]
    (.letOp (n := 65) (.out (π.pc code 38) (movR64M64Effect (π.pc code 38) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 66) (.exec (π.pc code 38) (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 38) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 38) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 67) (.out (π.pc code 39) (cmpR64M64Effect (π.pc code 39) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[65, 3]
    (.letOp (n := 68) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 39) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 39) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 69) (.pure (condOp 4)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 35, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 7, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (leaR32Effect (π.pc code 29) 3 0 (.base 6 (.d8 0xd5))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (leaR32Effect (π.pc code 29) 3 0 (.base 6 (.d8 0xd5))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 30) (movR32Imm32Effect (π.pc code 30) 6 12 0x1) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR32Imm32Effect (π.pc code 30) 6 12 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 31) (andR32Imm8Effect (π.pc code 31) 3 0 0xfd) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (andR32Imm8Effect (π.pc code 31) 3 0 0xfd) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 8, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 6, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (cmpR32Imm8Effect (π.pc code 27) 3 6 0x20) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (cmpR32Imm8Effect (π.pc code 27) 3 6 0x20) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (leaR64Effect (π.pc code 21) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (leaR64Effect (π.pc code 21) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 22) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 22) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 23) (movzxR32M8Effect (π.pc code 23) 3 6 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 23) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 23) 3 6 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.out (π.pc code 24) (leaR32Effect (π.pc code 24) 3 0 (.base 6 (.d8 0xf7))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (leaR32Effect (π.pc code 24) 3 0 (.base 6 (.d8 0xf7))) (Reg.operands [.gpr 6] [])) #v[58]
    (.letOp (n := 62) (.out (π.pc code 25) (cmpR32Imm8Effect (π.pc code 25) 3 0 0x4) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[60]
    (.letOp (n := 63) (.out (π.pc code 25) (cmpR32Imm8Effect (π.pc code 25) 3 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (cmpR32Imm8Effect (π.pc code 25) 3 0 0x4) (Reg.operands [.gpr 0] [])) #v[60]
    (.letOp (n := 65) (.pure (condOp 6)) #v[62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 2, RegMap.args [(0, 60), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 4, RegMap.args [(0, 60), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (movR64M64Effect (π.pc code 18) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 18) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 19) (cmpR64M64Effect (π.pc code 19) 0 (.base 3 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.base 3 (.d32 0xb8)) s ((π.pc code 19) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 19) 0 (.base 3 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 32, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 3) (movR32R32Effect (π.pc code 3) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR32R32Effect (π.pc code 3) 2 6 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 0 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 0 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 62) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 63) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[61, 13]
    (.letOp (n := 64) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[61, 13]
    (.letOp (n := 65) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[63, 12]
    (.letOp (n := 66) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[63, 12]
    (.letOp (n := 67) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 68) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 69) (.out (π.pc code 9) (movR32R32Effect (π.pc code 9) 2 5 2) (EffectPart.reads (.reg (.gpr 5)) [.gpr 2] []) (.reg (.gpr 5))) #v[2]
    (.letOp (n := 70) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR32R32Effect (π.pc code 9) 2 5 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 71) (.out (π.pc code 10) (pushR64Effect (π.pc code 10) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 72) (.exec (π.pc code 10) (ForAllInputs (DataPushPre (π.pc code 10))) (pushR64Effect (π.pc code 10) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 73) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 74) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 75) (.out (π.pc code 12) (subR64Imm8Effect (π.pc code 12) 4 0x68) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (subR64Imm8Effect (π.pc code 12) 4 0x68) (Reg.operands [.gpr 4] [])) #v[71]
    (.letOp (n := 77) (.out (π.pc code 13) (movR32M32Effect (π.pc code 13) 13 (.sib 0 (some 6) 2 .none)) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0, .gpr 6] []) (.reg (.gpr 13))) #v[59, 57]
    (.letOp (n := 78) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.sib 0 (some 6) 2 .none) s ((π.pc code 13) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 13) 13 (.sib 0 (some 6) 2 .none)) (Reg.operands [.gpr 0, .gpr 6] [])) #v[59, 57]
    (.letOp (n := 79) (.out (π.pc code 14) (leaR64Effect (π.pc code 14) 0 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 80) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (leaR64Effect (π.pc code 14) 0 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 81) (.out (π.pc code 15) (movR32M32Effect (π.pc code 15) 14 (.sib 0 (some 6) 2 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0, .gpr 6] []) (.reg (.gpr 14))) #v[79, 57]
    (.letOp (n := 82) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.sib 0 (some 6) 2 .none) s ((π.pc code 15) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 15) 14 (.sib 0 (some 6) 2 .none)) (Reg.operands [.gpr 0, .gpr 6] [])) #v[79, 57]
    (.letOp (n := 83) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (fun _ => nopEffect (π.pc code 16) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 84) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (fun _ => nopEffect (π.pc code 17) 1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 79), (1, 1), (2, 2), (3, 73), (4, 75), (5, 69), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 77), (14, 81), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (cmpR32Imm8Effect (π.pc code 0) 3 6 0x2) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 0) (cmpR32Imm8Effect (π.pc code 0) 3 6 0x2) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (cmpR32Imm8Effect (π.pc code 0) 3 6 0x2) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 236, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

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
    (b139 π) .nil .nil) (.node (b203 π) .nil .nil)) (.node (b107 π) (.node (b171 π) .nil .nil)
    (.node (b235 π) .nil .nil))) (.node (b59 π) (.node (b91 π) (.node (b155 π) .nil .nil) (.node
    (b219 π) .nil .nil)) (.node (b123 π) (.node (b187 π) .nil .nil) .nil))))) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) (.node (b33 π) (.node (b65 π) (.node (b129 π) .nil .nil) (.node
    (b193 π) .nil .nil)) (.node (b97 π) (.node (b161 π) .nil .nil) (.node (b225 π) .nil .nil)))
    (.node (b49 π) (.node (b81 π) (.node (b145 π) .nil .nil) (.node (b209 π) .nil .nil)) (.node
    (b113 π) (.node (b177 π) .nil .nil) .nil))) (.node (b25 π) (.node (b41 π) (.node (b73 π)
    (.node (b137 π) .nil .nil) (.node (b201 π) .nil .nil)) (.node (b105 π) (.node
    (b169 π) .nil .nil) (.node (b233 π) .nil .nil))) (.node (b57 π) (.node (b89 π) (.node
    (b153 π) .nil .nil) (.node (b217 π) .nil .nil)) (.node (b121 π) (.node
    (b185 π) .nil .nil) .nil)))) (.node (b13 π) (.node (b21 π) (.node (b37 π) (.node (b69 π)
    (.node (b133 π) .nil .nil) (.node (b197 π) .nil .nil)) (.node (b101 π) (.node
    (b165 π) .nil .nil) (.node (b229 π) .nil .nil))) (.node (b53 π) (.node (b85 π) (.node
    (b149 π) .nil .nil) (.node (b213 π) .nil .nil)) (.node (b117 π) (.node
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
    (b140 π) .nil .nil) (.node (b204 π) .nil .nil)) (.node (b108 π) (.node (b172 π) .nil .nil)
    (.node (b236 π) .nil .nil))) (.node (b60 π) (.node (b92 π) (.node (b156 π) .nil .nil) (.node
    (b220 π) .nil .nil)) (.node (b124 π) (.node (b188 π) .nil .nil) .nil))))) (.node (b6 π) (.node
    (b10 π) (.node (b18 π) (.node (b34 π) (.node (b66 π) (.node (b130 π) .nil .nil) (.node
    (b194 π) .nil .nil)) (.node (b98 π) (.node (b162 π) .nil .nil) (.node (b226 π) .nil .nil)))
    (.node (b50 π) (.node (b82 π) (.node (b146 π) .nil .nil) (.node (b210 π) .nil .nil)) (.node
    (b114 π) (.node (b178 π) .nil .nil) .nil))) (.node (b26 π) (.node (b42 π) (.node (b74 π)
    (.node (b138 π) .nil .nil) (.node (b202 π) .nil .nil)) (.node (b106 π) (.node
    (b170 π) .nil .nil) (.node (b234 π) .nil .nil))) (.node (b58 π) (.node (b90 π) (.node
    (b154 π) .nil .nil) (.node (b218 π) .nil .nil)) (.node (b122 π) (.node
    (b186 π) .nil .nil) .nil)))) (.node (b14 π) (.node (b22 π) (.node (b38 π) (.node (b70 π)
    (.node (b134 π) .nil .nil) (.node (b198 π) .nil .nil)) (.node (b102 π) (.node
    (b166 π) .nil .nil) (.node (b230 π) .nil .nil))) (.node (b54 π) (.node (b86 π) (.node
    (b150 π) .nil .nil) (.node (b214 π) .nil .nil)) (.node (b118 π) (.node
    (b182 π) .nil .nil) .nil))) (.node (b30 π) (.node (b46 π) (.node (b78 π) (.node
    (b142 π) .nil .nil) (.node (b206 π) .nil .nil)) (.node (b110 π) (.node
    (b174 π) .nil .nil) .nil)) (.node (b62 π) (.node (b94 π) (.node (b158 π) .nil .nil) (.node
    (b222 π) .nil .nil)) (.node (b126 π) (.node (b190 π) .nil .nil) .nil)))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__floatscan", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40d880 : Nat := 0
noncomputable abbrev block_0x40d889 : Nat := 1
noncomputable abbrev block_0x40d8c0 : Nat := 2
noncomputable abbrev block_0x40d8d1 : Nat := 3
noncomputable abbrev block_0x40d8e4 : Nat := 4
noncomputable abbrev block_0x40d8e9 : Nat := 5
noncomputable abbrev block_0x40d8f7 : Nat := 6
noncomputable abbrev block_0x40d915 : Nat := 7
noncomputable abbrev block_0x40d920 : Nat := 8
noncomputable abbrev block_0x40d92e : Nat := 9
noncomputable abbrev block_0x40d93f : Nat := 10
noncomputable abbrev block_0x40d94a : Nat := 11
noncomputable abbrev block_0x40d956 : Nat := 12
noncomputable abbrev block_0x40d967 : Nat := 13
noncomputable abbrev block_0x40d972 : Nat := 14
noncomputable abbrev block_0x40d97e : Nat := 15
noncomputable abbrev block_0x40d98f : Nat := 16
noncomputable abbrev block_0x40d99a : Nat := 17
noncomputable abbrev block_0x40d9a6 : Nat := 18
noncomputable abbrev block_0x40d9b7 : Nat := 19
noncomputable abbrev block_0x40d9c2 : Nat := 20
noncomputable abbrev block_0x40d9ce : Nat := 21
noncomputable abbrev block_0x40d9df : Nat := 22
noncomputable abbrev block_0x40d9ea : Nat := 23
noncomputable abbrev block_0x40d9f6 : Nat := 24
noncomputable abbrev block_0x40da07 : Nat := 25
noncomputable abbrev block_0x40da12 : Nat := 26
noncomputable abbrev block_0x40da1e : Nat := 27
noncomputable abbrev block_0x40da2f : Nat := 28
noncomputable abbrev block_0x40da3a : Nat := 29
noncomputable abbrev block_0x40da46 : Nat := 30
noncomputable abbrev block_0x40da5f : Nat := 31
noncomputable abbrev block_0x40da6e : Nat := 32
noncomputable abbrev block_0x40da76 : Nat := 33
noncomputable abbrev block_0x40da84 : Nat := 34
noncomputable abbrev block_0x40da89 : Nat := 35
noncomputable abbrev block_0x40da91 : Nat := 36
noncomputable abbrev block_0x40da98 : Nat := 37
noncomputable abbrev block_0x40daa0 : Nat := 38
noncomputable abbrev block_0x40daa7 : Nat := 39
noncomputable abbrev block_0x40daaf : Nat := 40
noncomputable abbrev block_0x40dab6 : Nat := 41
noncomputable abbrev block_0x40dabe : Nat := 42
noncomputable abbrev block_0x40dac3 : Nat := 43
noncomputable abbrev block_0x40dacb : Nat := 44
noncomputable abbrev block_0x40dad0 : Nat := 45
noncomputable abbrev block_0x40dad8 : Nat := 46
noncomputable abbrev block_0x40dadd : Nat := 47
noncomputable abbrev block_0x40dae5 : Nat := 48
noncomputable abbrev block_0x40daea : Nat := 49
noncomputable abbrev block_0x40daf2 : Nat := 50
noncomputable abbrev block_0x40daf7 : Nat := 51
noncomputable abbrev block_0x40dafc : Nat := 52
noncomputable abbrev block_0x40db0a : Nat := 53
noncomputable abbrev block_0x40db19 : Nat := 54
noncomputable abbrev block_0x40db23 : Nat := 55
noncomputable abbrev block_0x40db3c : Nat := 56
noncomputable abbrev block_0x40db49 : Nat := 57
noncomputable abbrev block_0x40db56 : Nat := 58
noncomputable abbrev block_0x40db5e : Nat := 59
noncomputable abbrev block_0x40db63 : Nat := 60
noncomputable abbrev block_0x40db6b : Nat := 61
noncomputable abbrev block_0x40db70 : Nat := 62
noncomputable abbrev block_0x40db78 : Nat := 63
noncomputable abbrev block_0x40db83 : Nat := 64
noncomputable abbrev block_0x40db8d : Nat := 65
noncomputable abbrev block_0x40db92 : Nat := 66
noncomputable abbrev block_0x40db9d : Nat := 67
noncomputable abbrev block_0x40dba5 : Nat := 68
noncomputable abbrev block_0x40dbaa : Nat := 69
noncomputable abbrev block_0x40dbb3 : Nat := 70
noncomputable abbrev block_0x40dbb8 : Nat := 71
noncomputable abbrev block_0x40dbc2 : Nat := 72
noncomputable abbrev block_0x40dbcf : Nat := 73
noncomputable abbrev block_0x40dbd5 : Nat := 74
noncomputable abbrev block_0x40dbe0 : Nat := 75
noncomputable abbrev block_0x40dbe4 : Nat := 76
noncomputable abbrev block_0x40dc00 : Nat := 77
noncomputable abbrev block_0x40dc0e : Nat := 78
noncomputable abbrev block_0x40dc13 : Nat := 79
noncomputable abbrev block_0x40dc18 : Nat := 80
noncomputable abbrev block_0x40dc23 : Nat := 81
noncomputable abbrev block_0x40dc2b : Nat := 82
noncomputable abbrev block_0x40dc38 : Nat := 83
noncomputable abbrev block_0x40dc43 : Nat := 84
noncomputable abbrev block_0x40dc47 : Nat := 85
noncomputable abbrev block_0x40dc4f : Nat := 86
noncomputable abbrev block_0x40dc51 : Nat := 87
noncomputable abbrev block_0x40dc59 : Nat := 88
noncomputable abbrev block_0x40dc5e : Nat := 89
noncomputable abbrev block_0x40dc63 : Nat := 90
noncomputable abbrev block_0x40dc70 : Nat := 91
noncomputable abbrev block_0x40dc7d : Nat := 92
noncomputable abbrev block_0x40dc88 : Nat := 93
noncomputable abbrev block_0x40dc9e : Nat := 94
noncomputable abbrev block_0x40dcab : Nat := 95
noncomputable abbrev block_0x40dcb6 : Nat := 96
noncomputable abbrev block_0x40dcbb : Nat := 97
noncomputable abbrev block_0x40dcc6 : Nat := 98
noncomputable abbrev block_0x40dccb : Nat := 99
noncomputable abbrev block_0x40dcd7 : Nat := 100
noncomputable abbrev block_0x40dcdb : Nat := 101
noncomputable abbrev block_0x40dce4 : Nat := 102
noncomputable abbrev block_0x40dce9 : Nat := 103
noncomputable abbrev block_0x40dcf6 : Nat := 104
noncomputable abbrev block_0x40dd03 : Nat := 105
noncomputable abbrev block_0x40dd0e : Nat := 106
noncomputable abbrev block_0x40dd13 : Nat := 107
noncomputable abbrev block_0x40dd1c : Nat := 108
noncomputable abbrev block_0x40dd22 : Nat := 109
noncomputable abbrev block_0x40dd2a : Nat := 110
noncomputable abbrev block_0x40dd33 : Nat := 111
noncomputable abbrev block_0x40dd40 : Nat := 112
noncomputable abbrev block_0x40dd4b : Nat := 113
noncomputable abbrev block_0x40dd53 : Nat := 114
noncomputable abbrev block_0x40dd62 : Nat := 115
noncomputable abbrev block_0x40dd6b : Nat := 116
noncomputable abbrev block_0x40dd74 : Nat := 117
noncomputable abbrev block_0x40dd7f : Nat := 118
noncomputable abbrev block_0x40dd85 : Nat := 119
noncomputable abbrev block_0x40dd9b : Nat := 120
noncomputable abbrev block_0x40dd9f : Nat := 121
noncomputable abbrev block_0x40dda7 : Nat := 122
noncomputable abbrev block_0x40ddbe : Nat := 123
noncomputable abbrev block_0x40dde0 : Nat := 124
noncomputable abbrev block_0x40ddff : Nat := 125
noncomputable abbrev block_0x40de05 : Nat := 126
noncomputable abbrev block_0x40de16 : Nat := 127
noncomputable abbrev block_0x40de28 : Nat := 128
noncomputable abbrev block_0x40de2d : Nat := 129
noncomputable abbrev block_0x40de39 : Nat := 130
noncomputable abbrev block_0x40de44 : Nat := 131
noncomputable abbrev block_0x40de4d : Nat := 132
noncomputable abbrev block_0x40de57 : Nat := 133
noncomputable abbrev block_0x40de5e : Nat := 134
noncomputable abbrev block_0x40de60 : Nat := 135
noncomputable abbrev block_0x40de68 : Nat := 136
noncomputable abbrev block_0x40de72 : Nat := 137
noncomputable abbrev block_0x40de74 : Nat := 138
noncomputable abbrev block_0x40de76 : Nat := 139
noncomputable abbrev block_0x40de94 : Nat := 140
noncomputable abbrev block_0x40de9d : Nat := 141
noncomputable abbrev block_0x40dea6 : Nat := 142
noncomputable abbrev block_0x40deaf : Nat := 143
noncomputable abbrev block_0x40deb8 : Nat := 144
noncomputable abbrev block_0x40dec1 : Nat := 145
noncomputable abbrev block_0x40ded3 : Nat := 146
noncomputable abbrev block_0x40deed : Nat := 147
noncomputable abbrev block_0x40def8 : Nat := 148
noncomputable abbrev block_0x40deff : Nat := 149
noncomputable abbrev block_0x40df06 : Nat := 150
noncomputable abbrev block_0x40df22 : Nat := 151
noncomputable abbrev block_0x40df29 : Nat := 152
noncomputable abbrev block_0x40df45 : Nat := 153
noncomputable abbrev block_0x40df49 : Nat := 154
noncomputable abbrev block_0x40df4f : Nat := 155
noncomputable abbrev block_0x40df54 : Nat := 156
noncomputable abbrev block_0x40df65 : Nat := 157
noncomputable abbrev block_0x40df73 : Nat := 158
noncomputable abbrev block_0x40df87 : Nat := 159
noncomputable abbrev block_0x40df97 : Nat := 160
noncomputable abbrev block_0x40dfa1 : Nat := 161
noncomputable abbrev block_0x40dfc5 : Nat := 162
noncomputable abbrev block_0x40dfe3 : Nat := 163
noncomputable abbrev block_0x40dff5 : Nat := 164
noncomputable abbrev block_0x40e00a : Nat := 165
noncomputable abbrev block_0x40e010 : Nat := 166
noncomputable abbrev block_0x40e01c : Nat := 167
noncomputable abbrev block_0x40e021 : Nat := 168
noncomputable abbrev block_0x40e02c : Nat := 169
noncomputable abbrev block_0x40e032 : Nat := 170
noncomputable abbrev block_0x40e03a : Nat := 171
noncomputable abbrev block_0x40e040 : Nat := 172
noncomputable abbrev block_0x40e05e : Nat := 173
noncomputable abbrev block_0x40e060 : Nat := 174
noncomputable abbrev block_0x40e068 : Nat := 175
noncomputable abbrev block_0x40e071 : Nat := 176
noncomputable abbrev block_0x40e07f : Nat := 177
noncomputable abbrev block_0x40e086 : Nat := 178
noncomputable abbrev block_0x40e090 : Nat := 179
noncomputable abbrev block_0x40e096 : Nat := 180
noncomputable abbrev block_0x40e0a9 : Nat := 181
noncomputable abbrev block_0x40e0b3 : Nat := 182
noncomputable abbrev block_0x40e0bd : Nat := 183
noncomputable abbrev block_0x40e0c7 : Nat := 184
noncomputable abbrev block_0x40e0d1 : Nat := 185
noncomputable abbrev block_0x40e0df : Nat := 186
noncomputable abbrev block_0x40e0f3 : Nat := 187
noncomputable abbrev block_0x40e0fc : Nat := 188
noncomputable abbrev block_0x40e106 : Nat := 189
noncomputable abbrev block_0x40e10b : Nat := 190
noncomputable abbrev block_0x40e10d : Nat := 191
noncomputable abbrev block_0x40e116 : Nat := 192
noncomputable abbrev block_0x40e12b : Nat := 193
noncomputable abbrev block_0x40e13a : Nat := 194
noncomputable abbrev block_0x40e141 : Nat := 195
noncomputable abbrev block_0x40e151 : Nat := 196
noncomputable abbrev block_0x40e160 : Nat := 197
noncomputable abbrev block_0x40e16d : Nat := 198
noncomputable abbrev block_0x40e172 : Nat := 199
noncomputable abbrev block_0x40e183 : Nat := 200
noncomputable abbrev block_0x40e18e : Nat := 201
noncomputable abbrev block_0x40e19a : Nat := 202
noncomputable abbrev block_0x40e1a4 : Nat := 203
noncomputable abbrev block_0x40e1a9 : Nat := 204
noncomputable abbrev block_0x40e1cb : Nat := 205
noncomputable abbrev block_0x40e1d7 : Nat := 206
noncomputable abbrev block_0x40e1e8 : Nat := 207
noncomputable abbrev block_0x40e1f3 : Nat := 208
noncomputable abbrev block_0x40e1ff : Nat := 209
noncomputable abbrev block_0x40e210 : Nat := 210
noncomputable abbrev block_0x40e21b : Nat := 211
noncomputable abbrev block_0x40e227 : Nat := 212
noncomputable abbrev block_0x40e238 : Nat := 213
noncomputable abbrev block_0x40e246 : Nat := 214
noncomputable abbrev block_0x40e254 : Nat := 215
noncomputable abbrev block_0x40e265 : Nat := 216
noncomputable abbrev block_0x40e270 : Nat := 217
noncomputable abbrev block_0x40e279 : Nat := 218
noncomputable abbrev block_0x40e285 : Nat := 219
noncomputable abbrev block_0x40e299 : Nat := 220
noncomputable abbrev block_0x40e29f : Nat := 221
noncomputable abbrev block_0x40e2a3 : Nat := 222
noncomputable abbrev block_0x40e2ad : Nat := 223
noncomputable abbrev block_0x40e2b5 : Nat := 224
noncomputable abbrev block_0x40e2bf : Nat := 225
noncomputable abbrev block_0x40e2c4 : Nat := 226
noncomputable abbrev block_0x40e2c9 : Nat := 227
noncomputable abbrev block_0x40e2cf : Nat := 228
noncomputable abbrev block_0x40e2d9 : Nat := 229
noncomputable abbrev block_0x40e2e0 : Nat := 230
noncomputable abbrev block_0x40e2e4 : Nat := 231
noncomputable abbrev block_0x40e2ee : Nat := 232
noncomputable abbrev block_0x40e2f2 : Nat := 233
noncomputable abbrev block_0x40e2fc : Nat := 234
noncomputable abbrev block_0x40e30a : Nat := 235
noncomputable abbrev block_0x40e314 : Nat := 236

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 237 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 237 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__floatscan
