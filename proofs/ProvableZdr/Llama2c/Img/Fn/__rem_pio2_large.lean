/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comisd
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Cvttpd2dq
import X86Proofs.Lift.Generated.Footprints.Cvttsd2si
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomisd
import X86Proofs.Lift.Generated.Footprints.Unpcklpd
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorpd
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x41, 0x57, 0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0xC9, 0x41, 0x56, 0x41, 0x55,
    0x41, 0x54, 0x55, 0x48, 0x89, 0xFD, 0x53, 0x8D, 0x59, 0xFF, 0x48, 0x81, 0xEC, 0x88, 0x02, 0x00,
    0x00, 0x48, 0x89, 0x74, 0x24, 0x38, 0x89, 0xD6, 0x49, 0x63, 0xD0, 0x89, 0x54, 0x24, 0x40, 0x44,
    0x8B, 0x34, 0x90, 0x83, 0xFE, 0xEC, 0x7C, 0x54, 0x8D, 0x56, 0xFD, 0x48, 0x63, 0xC2, 0xC1, 0xFA,
    0x1F, 0x48, 0x69, 0xC0, 0xAB, 0xAA, 0xAA, 0x2A, 0x48, 0xC1, 0xF8, 0x22, 0x29, 0xD0, 0x89, 0x44,
    0x24, 0x1C, 0x83, 0xC0, 0x01, 0x8D, 0x14, 0x85, 0x00, 0x00, 0x00, 0x00, 0x29, 0xD0, 0xC1, 0xE0,
    0x03, 0x8B, 0x4C, 0x24, 0x1C, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x01, 0xC6, 0x41, 0x8D,
    0x14, 0x1E, 0x29, 0xD9, 0x48, 0x63, 0xC1, 0x4C, 0x8D, 0x04, 0x87, 0x48, 0x8D, 0xBC, 0x24, 0xA0,
    0x00, 0x00, 0x00, 0x31, 0xC0, 0x48, 0x89, 0x7C, 0x24, 0x10, 0xEB, 0x22, 0xC7, 0x44, 0x24, 0x1C,
    0x00, 0x00, 0x00, 0x00, 0xB8, 0xE8, 0xFF, 0xFF, 0xFF, 0xEB, 0xC6, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x48, 0x8B, 0x7C, 0x24, 0x10, 0xF2, 0x0F, 0x11, 0x04, 0xC7, 0x48, 0x83, 0xC0, 0x01, 0x39, 0xC2,
    0x7C, 0x16, 0x89, 0xCF, 0x66, 0x0F, 0xEF, 0xC0, 0x01, 0xC7, 0x78, 0xE4, 0x66, 0x0F, 0xEF, 0xC0,
    0xF2, 0x41, 0x0F, 0x2A, 0x04, 0x80, 0xEB, 0xD8, 0x48, 0x8B, 0x4C, 0x24, 0x10, 0x49, 0x63, 0xC1,
    0x4C, 0x8D, 0xA4, 0x24, 0xE0, 0x01, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x28, 0x48, 0x83, 0xE8,
    0x01, 0x48, 0x8D, 0x3C, 0xC1, 0x48, 0x89, 0x44, 0x24, 0x30, 0x31, 0xC9, 0xEB, 0x3A, 0x66, 0x66,
    0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0xF2, 0x0F, 0x10, 0x44, 0xC5, 0x00, 0xF2, 0x0F, 0x59, 0x02, 0x48, 0x83, 0xC0, 0x01, 0x48, 0x83,
    0xEA, 0x08, 0xF2, 0x0F, 0x58, 0xC8, 0x39, 0xC3, 0x7D, 0xE6, 0xF2, 0x41, 0x0F, 0x11, 0x0C, 0xCC,
    0x48, 0x83, 0xC7, 0x08, 0x48, 0x83, 0xC1, 0x01, 0x41, 0x39, 0xCE, 0x7C, 0x0B, 0x48, 0x89, 0xFA,
    0x31, 0xC0, 0x66, 0x0F, 0xEF, 0xC9, 0xEB, 0xDE, 0x4C, 0x8D, 0x7C, 0x24, 0x50, 0x49, 0x63, 0xC6,
    0xF2, 0x0F, 0x10, 0x25, 0x00, 0x00, 0x00, 0x00, 0x45, 0x89, 0xF5, 0x49, 0x8D, 0x04, 0x87, 0x48,
    0x89, 0x44, 0x24, 0x20, 0xE9, 0x73, 0x03, 0x00, 0x00, 0x66, 0x0F, 0x28, 0xC8, 0x83, 0xE9, 0x01,
    0x48, 0x83, 0xC7, 0x04, 0xF2, 0x0F, 0x59, 0xCC, 0xF2, 0x44, 0x0F, 0x2C, 0xC1, 0x66, 0x0F, 0xEF,
    0xC9, 0xF2, 0x41, 0x0F, 0x2A, 0xC8, 0x66, 0x0F, 0x28, 0xD1, 0xF2, 0x0F, 0x58, 0x08, 0xF2, 0x0F,
    0x59, 0xD3, 0xF2, 0x0F, 0x5C, 0xC2, 0xF2, 0x44, 0x0F, 0x2C, 0xC0, 0x66, 0x0F, 0x28, 0xC1, 0x44,
    0x89, 0x47, 0xFC, 0x48, 0x83, 0xE8, 0x08, 0x85, 0xC9, 0x7F, 0xBE, 0x89, 0xF7, 0x48, 0x89, 0x54,
    0x24, 0x08, 0x89, 0x74, 0x24, 0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x28, 0xC8, 0xF2,
    0x0F, 0x10, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x11, 0x0C, 0x24, 0xF2, 0x0F, 0x59, 0xC1,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x10, 0x0C, 0x24, 0x8B, 0x74, 0x24, 0x18, 0xF2, 0x0F,
    0x59, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x54, 0x24, 0x08, 0x85, 0xF6, 0xF2, 0x0F, 0x10,
    0x25, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x5C, 0xC8, 0x66, 0x0F, 0xEF, 0xC0, 0xF2, 0x44, 0x0F,
    0x2C, 0xC9, 0xF2, 0x41, 0x0F, 0x2A, 0xC1, 0xF2, 0x0F, 0x5C, 0xC8, 0x7E, 0x7B, 0x41, 0x8D, 0x7D,
    0xFF, 0xB9, 0x18, 0x00, 0x00, 0x00, 0x48, 0x63, 0xFF, 0x29, 0xF1, 0x8B, 0x44, 0xBC, 0x50, 0x41,
    0x89, 0xC0, 0x41, 0xD3, 0xF8, 0x45, 0x01, 0xC1, 0x41, 0xD3, 0xE0, 0xB9, 0x17, 0x00, 0x00, 0x00,
    0x44, 0x29, 0xC0, 0x29, 0xF1, 0x89, 0x44, 0xBC, 0x50, 0xD3, 0xF8, 0x89, 0xC1, 0x85, 0xC0, 0x0F,
    0x8F, 0xA9, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC0, 0x66, 0x0F, 0x2E, 0xC8, 0x0F, 0x8A, 0x00,
    0x03, 0x00, 0x00, 0x0F, 0x85, 0xFA, 0x02, 0x00, 0x00, 0x45, 0x8D, 0x45, 0xFF, 0x31, 0xFF, 0x45,
    0x89, 0xC2, 0x49, 0x63, 0xC0, 0x45, 0x29, 0xF2, 0x41, 0x83, 0xE2, 0x01, 0x0F, 0x85, 0xAB, 0x01,
    0x00, 0x00, 0x41, 0x39, 0xC6, 0x0F, 0x8F, 0xAF, 0x01, 0x00, 0x00, 0x41, 0x8B, 0x3C, 0x87, 0x48,
    0x83, 0xE8, 0x01, 0xE9, 0x95, 0x01, 0x00, 0x00, 0x75, 0x31, 0x41, 0x8D, 0x45, 0xFF, 0x48, 0x98,
    0x8B, 0x4C, 0x84, 0x50, 0xC1, 0xF9, 0x17, 0x85, 0xC9, 0x7E, 0xAA, 0x41, 0x83, 0xC1, 0x01, 0x45,
    0x85, 0xED, 0x7F, 0x56, 0x83, 0xF9, 0x02, 0x75, 0x9C, 0xF2, 0x0F, 0x10, 0x2D, 0x00, 0x00, 0x00,
    0x00, 0xF2, 0x0F, 0x5C, 0xE9, 0x66, 0x0F, 0x28, 0xCD, 0xEB, 0x8A, 0x31, 0xC9, 0x66, 0x0F, 0x2F,
    0x0D, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x82, 0x7A, 0xFF, 0xFF, 0xFF, 0x41, 0x83, 0xC1, 0x01, 0xB9,
    0x02, 0x00, 0x00, 0x00, 0x45, 0x85, 0xED, 0x7F, 0x21, 0xF2, 0x0F, 0x10, 0x3D, 0x00, 0x00, 0x00,
    0x00, 0xF2, 0x0F, 0x5C, 0xF9, 0x66, 0x0F, 0x28, 0xCF, 0xE9, 0x57, 0xFF, 0xFF, 0xFF, 0x41, 0x83,
    0xC1, 0x01, 0x45, 0x31, 0xC0, 0x45, 0x85, 0xED, 0x7E, 0x47, 0x45, 0x8B, 0x07, 0x4C, 0x89, 0xF8,
    0x4D, 0x89, 0xFA, 0x31, 0xFF, 0x45, 0x85, 0xC0, 0x0F, 0x84, 0xB5, 0x00, 0x00, 0x00, 0x41, 0xBB,
    0x00, 0x00, 0x00, 0x01, 0x45, 0x29, 0xC3, 0x45, 0x89, 0x1A, 0x41, 0xBA, 0xFF, 0xFF, 0xFF, 0x00,
    0xEB, 0x09, 0x45, 0x89, 0xD0, 0x44, 0x2B, 0x00, 0x44, 0x89, 0x00, 0x83, 0xC7, 0x01, 0x48, 0x83,
    0xC0, 0x04, 0x41, 0x39, 0xFD, 0x7F, 0xEB, 0x41, 0xB8, 0x01, 0x00, 0x00, 0x00, 0x85, 0xF6, 0x7E,
    0x12, 0x83, 0xFE, 0x01, 0x0F, 0x84, 0x94, 0x00, 0x00, 0x00, 0x83, 0xFE, 0x02, 0x0F, 0x84, 0x9E,
    0x00, 0x00, 0x00, 0x83, 0xF9, 0x02, 0x0F, 0x85, 0xE9, 0xFE, 0xFF, 0xFF, 0xF2, 0x0F, 0x10, 0x35,
    0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x5C, 0xF1, 0x66, 0x0F, 0x28, 0xCE, 0x45, 0x85, 0xC0, 0x0F,
    0x84, 0xD0, 0xFE, 0xFF, 0xFF, 0xF2, 0x0F, 0x10, 0x05, 0x00, 0x00, 0x00, 0x00, 0x89, 0xF7, 0x48,
    0x89, 0x54, 0x24, 0x48, 0x89, 0x4C, 0x24, 0x44, 0x44, 0x89, 0x4C, 0x24, 0x18, 0x89, 0x34, 0x24,
    0xF2, 0x0F, 0x11, 0x74, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x10, 0x4C, 0x24,
    0x08, 0x48, 0x8B, 0x54, 0x24, 0x48, 0xF2, 0x0F, 0x10, 0x25, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x4C,
    0x24, 0x44, 0xF2, 0x0F, 0x5C, 0xC8, 0x44, 0x8B, 0x4C, 0x24, 0x18, 0x8B, 0x34, 0x24, 0xE9, 0x82,
    0xFE, 0xFF, 0xFF, 0x83, 0xC7, 0x01, 0x48, 0x83, 0xC0, 0x04, 0x41, 0x39, 0xFD, 0x0F, 0x8E, 0x6A,
    0xFF, 0xFF, 0xFF, 0x44, 0x8B, 0x00, 0x49, 0x89, 0xC2, 0xE9, 0x27, 0xFF, 0xFF, 0xFF, 0x41, 0x8D,
    0x45, 0xFF, 0x48, 0x98, 0x81, 0x64, 0x84, 0x50, 0xFF, 0xFF, 0x7F, 0x00, 0xE9, 0x62, 0xFF, 0xFF,
    0xFF, 0x41, 0x8D, 0x45, 0xFF, 0x48, 0x98, 0x81, 0x64, 0x84, 0x50, 0xFF, 0xFF, 0x3F, 0x00, 0xE9,
    0x4F, 0xFF, 0xFF, 0xFF, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90]

noncomputable def bytes1 : List UInt8 :=
  [0x41, 0x0B, 0x3C, 0x87, 0x41, 0x0B, 0x7C, 0x87, 0xFC, 0x48, 0x83, 0xE8, 0x02, 0x41, 0x39, 0xC6,
    0x7E, 0xEE, 0x85, 0xFF, 0x0F, 0x85, 0xD5, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x20, 0x41,
    0xB8, 0x01, 0x00, 0x00, 0x00, 0xEB, 0x0D, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x41, 0x83, 0xC0, 0x01, 0x8B, 0x48, 0xFC, 0x48, 0x83, 0xE8, 0x04, 0x85, 0xC9, 0x74, 0xF1, 0x48,
    0x8B, 0x44, 0x24, 0x30, 0x45, 0x01, 0xE8, 0x41, 0x83, 0xC5, 0x01, 0x4C, 0x8D, 0x1D, 0x00, 0x00,
    0x00, 0x00, 0x49, 0x63, 0xCD, 0x4C, 0x8D, 0x14, 0x01, 0x48, 0x8B, 0x44, 0x24, 0x10, 0x4A, 0x8D,
    0x3C, 0xD0, 0x8B, 0x44, 0x24, 0x1C, 0x44, 0x01, 0xE8, 0x48, 0x98, 0x48, 0x29, 0xD0, 0x4D, 0x8D,
    0x0C, 0x83, 0x48, 0x8B, 0x44, 0x24, 0x28, 0x48, 0x01, 0xC2, 0x49, 0x29, 0xD2, 0xEB, 0x29, 0x90,
    0xF2, 0x0F, 0x10, 0x44, 0xC5, 0x00, 0xF2, 0x0F, 0x59, 0x02, 0x48, 0x83, 0xC0, 0x01, 0x48, 0x83,
    0xEA, 0x08, 0xF2, 0x0F, 0x58, 0xC8, 0x39, 0xC3, 0x7D, 0xE6, 0xF2, 0x41, 0x0F, 0x11, 0x0C, 0xCC,
    0x48, 0x83, 0xC7, 0x08, 0x48, 0x83, 0xC1, 0x01, 0x41, 0x39, 0xC8, 0x7C, 0x1C, 0x66, 0x0F, 0xEF,
    0xC0, 0x48, 0x89, 0xFA, 0x66, 0x0F, 0xEF, 0xC9, 0x31, 0xC0, 0xF2, 0x41, 0x0F, 0x2A, 0x44, 0x89,
    0xFC, 0xF2, 0x42, 0x0F, 0x11, 0x04, 0xD7, 0xEB, 0xCD, 0x45, 0x89, 0xC5, 0x49, 0x63, 0xD5, 0xF2,
    0x0F, 0x10, 0x1D, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xFF, 0x44, 0x89, 0xE9, 0xF2, 0x0F, 0x10,
    0x84, 0xD4, 0xE0, 0x01, 0x00, 0x00, 0x49, 0x8D, 0x04, 0xD4, 0xE9, 0xA4, 0xFC, 0xFF, 0xFF, 0x45,
    0x89, 0xC5, 0x83, 0xEE, 0x18, 0x49, 0x8D, 0x04, 0x97, 0xEB, 0x07, 0x41, 0x83, 0xED, 0x01, 0x83,
    0xEE, 0x18, 0x8B, 0x50, 0xFC, 0x48, 0x83, 0xE8, 0x04, 0x85, 0xD2, 0x74, 0xEE, 0xF2, 0x0F, 0x10,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x89, 0xF7, 0x89, 0x4C, 0x24, 0x18, 0x44, 0x89, 0x0C, 0x24, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x49, 0x63, 0xFD, 0x44, 0x8B, 0x0C, 0x24, 0x8B, 0x4C, 0x24, 0x18, 0xF2,
    0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x28, 0xC8, 0x48, 0x89, 0xF8, 0xE9, 0xB9,
    0x00, 0x00, 0x00, 0x89, 0xF7, 0x66, 0x0F, 0x28, 0xC1, 0x48, 0x89, 0x54, 0x24, 0x10, 0xF7, 0xDF,
    0x89, 0x4C, 0x24, 0x08, 0x44, 0x89, 0x4C, 0x24, 0x18, 0x89, 0x34, 0x24, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0xF2, 0x0F, 0x10, 0x1D, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x34, 0x24, 0x44, 0x8B, 0x4C, 0x24,
    0x18, 0x8B, 0x4C, 0x24, 0x08, 0x66, 0x0F, 0x2F, 0xC3, 0x48, 0x8B, 0x54, 0x24, 0x10, 0x72, 0x3A,
    0xF2, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC9, 0x41, 0x83, 0xC5, 0x01,
    0x83, 0xC6, 0x18, 0xF2, 0x0F, 0x59, 0xD0, 0xF2, 0x0F, 0x2C, 0xC2, 0xF2, 0x0F, 0x2A, 0xC8, 0xF2,
    0x0F, 0x59, 0xCB, 0xF2, 0x0F, 0x5C, 0xC1, 0x66, 0x0F, 0x14, 0xC2, 0x66, 0x0F, 0xE6, 0xC0, 0x66,
    0x0F, 0xD6, 0x44, 0x94, 0x50, 0xE9, 0x53, 0xFF, 0xFF, 0xFF, 0xF2, 0x0F, 0x2C, 0xC0, 0x89, 0x44,
    0x94, 0x50, 0xE9, 0x46, 0xFF, 0xFF, 0xFF, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x00,
    0x66, 0x0F, 0xEF, 0xC0, 0xF2, 0x41, 0x0F, 0x2A, 0x04, 0x87, 0xF2, 0x0F, 0x59, 0xC1, 0xF2, 0x0F,
    0x59, 0xCA, 0xF2, 0x41, 0x0F, 0x11, 0x04, 0xC4, 0x48, 0x83, 0xE8, 0x01, 0x85, 0xC0, 0x79, 0xE0,
    0x4C, 0x8D, 0x14, 0xFD, 0x00, 0x00, 0x00, 0x00, 0x45, 0x89, 0xE8, 0x31, 0xD2, 0x4D, 0x01, 0xD4,
    0x48, 0x8D, 0x35, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x38, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0xF2, 0x0F, 0x10, 0x04, 0xC6, 0xF2, 0x41, 0x0F, 0x59, 0x04, 0xC4, 0x48, 0x83, 0xC0, 0x01, 0xF2,
    0x0F, 0x58, 0xC8, 0x41, 0x39, 0xC6, 0x7C, 0x04, 0x39, 0xD0, 0x7E, 0xE4, 0xF2, 0x0F, 0x11, 0x8C,
    0xD4, 0x40, 0x01, 0x00, 0x00, 0x41, 0x83, 0xE8, 0x01, 0x48, 0x83, 0xC2, 0x01, 0x49, 0x83, 0xEC,
    0x08, 0x45, 0x85, 0xC0, 0x78, 0x08, 0x31, 0xC0, 0x66, 0x0F, 0xEF, 0xC9, 0xEB, 0xD5, 0x8B, 0x44,
    0x24, 0x40, 0x83, 0xF8, 0x02, 0x7F, 0x18, 0x85, 0xC0, 0x0F, 0x8F, 0xA7, 0x00, 0x00, 0x00, 0x66,
    0x0F, 0xEF, 0xC0, 0x48, 0x8D, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x74, 0x29, 0xEB, 0x40, 0x83,
    0x7C, 0x24, 0x40, 0x03, 0x75, 0x39, 0x4C, 0x8D, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x44, 0x89,
    0xEE, 0x4B, 0x8D, 0x04, 0x10, 0x48, 0x89, 0xC2, 0xE9, 0xD5, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x58,
    0x04, 0xF8, 0x48, 0x83, 0xEF, 0x01, 0x85, 0xFF, 0x79, 0xF3, 0x85, 0xC9, 0x74, 0x08, 0x66, 0x0F,
    0x57, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x38, 0xF2, 0x0F, 0x11, 0x00, 0x48,
    0x81, 0xC4, 0x88, 0x02, 0x00, 0x00, 0x44, 0x89, 0xC8, 0x5B, 0x83, 0xE0, 0x07, 0x5D, 0x41, 0x5C,
    0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0xF2, 0x0F, 0x58, 0x0C, 0xF8, 0x48, 0x83, 0xEF, 0x01,
    0x85, 0xFF, 0x79, 0xF3, 0x66, 0x0F, 0x28, 0xC1, 0x85, 0xC9, 0x74, 0x08, 0x66, 0x0F, 0x57, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x38, 0x48, 0x8D, 0x94, 0x24, 0x40, 0x01, 0x00,
    0x00, 0xF2, 0x0F, 0x11, 0x00, 0x31, 0xC0, 0xF2, 0x0F, 0x10, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00,
    0xF2, 0x0F, 0x5C, 0xC1, 0xEB, 0x13, 0x66, 0x0F, 0xEF, 0xC9, 0x48, 0x8D, 0x84, 0x24, 0x40, 0x01,
    0x00, 0x00, 0xEB, 0xBC, 0xF2, 0x0F, 0x58, 0x04, 0xC2, 0x48, 0x83, 0xC0, 0x01, 0x41, 0x39, 0xC5,
    0x7D, 0xF2, 0x85, 0xC9, 0x74, 0x08, 0x66, 0x0F, 0x57, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B,
    0x44, 0x24, 0x38, 0xF2, 0x0F, 0x11, 0x40, 0x08, 0xE9, 0x72, 0xFF, 0xFF, 0xFF, 0xF2, 0x0F, 0x10,
    0x02, 0xF2, 0x0F, 0x10, 0x52, 0x08, 0x83, 0xEE, 0x01, 0x66, 0x0F, 0x28, 0xC8, 0xF2, 0x0F, 0x58,
    0xCA, 0xF2, 0x0F, 0x5C, 0xC1, 0xF2, 0x0F, 0x11, 0x0A, 0xF2, 0x0F, 0x58, 0xC2, 0xF2, 0x0F, 0x11,
    0x42, 0x08, 0x48, 0x83, 0xEA, 0x08, 0x85, 0xF6, 0x7F, 0xD3, 0xEB, 0x26, 0xF2, 0x0F, 0x10, 0x00,
    0xF2, 0x0F, 0x10, 0x50, 0x08, 0x41, 0x83, 0xED, 0x01, 0x66, 0x0F, 0x28, 0xC8, 0xF2, 0x0F, 0x58,
    0xCA, 0xF2, 0x0F, 0x5C, 0xC1, 0xF2, 0x0F, 0x11, 0x08, 0xF2, 0x0F, 0x58, 0xC2, 0xF2, 0x0F, 0x11,
    0x40, 0x08, 0x48, 0x83, 0xE8, 0x08, 0x41, 0x83, 0xFD, 0x01, 0x7F, 0xD0, 0x66, 0x0F, 0xEF, 0xC0,
    0x40, 0xF6, 0xC7, 0x01, 0x75, 0x0F, 0x83, 0xFF, 0x01, 0x7E, 0x22, 0xF2, 0x41, 0x0F, 0x58, 0x04,
    0xF8, 0x48, 0x83, 0xEF, 0x01, 0x83, 0xFF, 0x01, 0x7E, 0x13, 0xF2, 0x41, 0x0F, 0x58, 0x04, 0xF8,
    0xF2, 0x41, 0x0F, 0x58, 0x44, 0xF8, 0xF8, 0x48, 0x83, 0xEF, 0x02, 0xEB, 0xE8, 0x66, 0x0F, 0x28,
    0x8C, 0x24, 0x40, 0x01, 0x00, 0x00, 0x85, 0xC9, 0x75, 0x12, 0x48, 0x8B, 0x44, 0x24, 0x38, 0x0F,
    0x11, 0x08, 0xF2, 0x0F, 0x11, 0x40, 0x10, 0xE9, 0xC3, 0xFE, 0xFF, 0xFF, 0xF2, 0x0F, 0x10, 0x15]

noncomputable def bytes2 : List UInt8 :=
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x38, 0x66, 0x0F, 0x57, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x66, 0x0F, 0x14, 0xD2, 0x66, 0x0F, 0x57, 0xCA, 0xF2, 0x0F, 0x11, 0x40, 0x10, 0x0F, 0x11,
    0x08, 0xE9, 0x99, 0xFE, 0xFF, 0xFF]

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1, bytes2].flatten
  instrs := [(0x0, 2), (0x2, 7), (0x9, 3), (0xc, 2), (0xe, 2), (0x10, 2), (0x12, 1), (0x13, 3),
    (0x16, 1), (0x17, 3), (0x1a, 7), (0x21, 5), (0x26, 2), (0x28, 3), (0x2b, 4), (0x2f, 4),
    (0x33, 3), (0x36, 2), (0x38, 3), (0x3b, 3), (0x3e, 3), (0x41, 7), (0x48, 4), (0x4c, 2),
    (0x4e, 4), (0x52, 3), (0x55, 7), (0x5c, 2), (0x5e, 3), (0x61, 4), (0x65, 7), (0x6c, 2),
    (0x6e, 4), (0x72, 2), (0x74, 3), (0x77, 4), (0x7b, 8), (0x83, 2), (0x85, 5), (0x8a, 2),
    (0x8c, 8), (0x94, 5), (0x99, 2), (0xa0, 5), (0xa5, 5), (0xaa, 4), (0xae, 2), (0xb0, 2),
    (0xb2, 2), (0xb4, 4), (0xb8, 2), (0xba, 2), (0xbc, 4), (0xc0, 6), (0xc6, 2), (0xc8, 5),
    (0xcd, 3), (0xd0, 8), (0xd8, 5), (0xdd, 4), (0xe1, 4), (0xe5, 5), (0xea, 2), (0xec, 2),
    (0x100, 6), (0x106, 4), (0x10a, 4), (0x10e, 4), (0x112, 4), (0x116, 2), (0x118, 2), (0x11a, 6),
    (0x120, 4), (0x124, 4), (0x128, 3), (0x12b, 2), (0x12d, 3), (0x130, 2), (0x132, 4), (0x136, 2),
    (0x138, 5), (0x13d, 3), (0x140, 8), (0x148, 3), (0x14b, 4), (0x14f, 5), (0x154, 5), (0x159, 4),
    (0x15d, 3), (0x160, 4), (0x164, 4), (0x168, 5), (0x16d, 4), (0x171, 5), (0x176, 4), (0x17a, 4),
    (0x17e, 4), (0x182, 4), (0x186, 5), (0x18b, 4), (0x18f, 4), (0x193, 4), (0x197, 2), (0x199, 2),
    (0x19b, 2), (0x19d, 5), (0x1a2, 4), (0x1a6, 5), (0x1ab, 4), (0x1af, 8), (0x1b7, 5), (0x1bc, 4),
    (0x1c0, 5), (0x1c5, 5), (0x1ca, 4), (0x1ce, 8), (0x1d6, 5), (0x1db, 2), (0x1dd, 8), (0x1e5, 4),
    (0x1e9, 4), (0x1ed, 5), (0x1f2, 5), (0x1f7, 4), (0x1fb, 2), (0x1fd, 4), (0x201, 5), (0x206, 3),
    (0x209, 2), (0x20b, 4), (0x20f, 3), (0x212, 3), (0x215, 3), (0x218, 3), (0x21b, 5), (0x220, 3),
    (0x223, 2), (0x225, 4), (0x229, 2), (0x22b, 2), (0x22d, 2), (0x22f, 6), (0x235, 4), (0x239, 4),
    (0x23d, 6), (0x243, 6), (0x249, 4), (0x24d, 2), (0x24f, 3), (0x252, 3), (0x255, 3), (0x258, 4),
    (0x25c, 6), (0x262, 3), (0x265, 6), (0x26b, 4), (0x26f, 4), (0x273, 5), (0x278, 2), (0x27a, 4),
    (0x27e, 2), (0x280, 4), (0x284, 3), (0x287, 2), (0x289, 2), (0x28b, 4), (0x28f, 3), (0x292, 2),
    (0x294, 3), (0x297, 2), (0x299, 8), (0x2a1, 4), (0x2a5, 4), (0x2a9, 2), (0x2ab, 2), (0x2ad, 8),
    (0x2b5, 6), (0x2bb, 4), (0x2bf, 5), (0x2c4, 3), (0x2c7, 2), (0x2c9, 8), (0x2d1, 4), (0x2d5, 4),
    (0x2d9, 5), (0x2de, 4), (0x2e2, 3), (0x2e5, 3), (0x2e8, 2), (0x2ea, 3), (0x2ed, 3), (0x2f0, 3),
    (0x2f3, 2), (0x2f5, 3), (0x2f8, 6), (0x2fe, 6), (0x304, 3), (0x307, 3), (0x30a, 6), (0x310, 2),
    (0x312, 3), (0x315, 3), (0x318, 3), (0x31b, 3), (0x31e, 4), (0x322, 3), (0x325, 2), (0x327, 6),
    (0x32d, 2), (0x32f, 2), (0x331, 3), (0x334, 6), (0x33a, 3), (0x33d, 6), (0x343, 3), (0x346, 6),
    (0x34c, 8), (0x354, 4), (0x358, 4), (0x35c, 3), (0x35f, 6), (0x365, 8), (0x36d, 2), (0x36f, 5),
    (0x374, 4), (0x378, 5), (0x37d, 3), (0x380, 6), (0x386, 5), (0x38b, 6), (0x391, 5), (0x396, 8),
    (0x39e, 4), (0x3a2, 4), (0x3a6, 5), (0x3ab, 3), (0x3ae, 5), (0x3b3, 3), (0x3b6, 4), (0x3ba, 3),
    (0x3bd, 6), (0x3c3, 3), (0x3c6, 3), (0x3c9, 5), (0x3ce, 4), (0x3d2, 2), (0x3d4, 8), (0x3dc, 5),
    (0x3e1, 4), (0x3e5, 2), (0x3e7, 8), (0x3ef, 5), (0x400, 4), (0x404, 5), (0x409, 4), (0x40d, 3),
    (0x410, 2), (0x412, 2), (0x414, 6), (0x41a, 5), (0x41f, 6), (0x425, 2), (0x430, 4), (0x434, 3),
    (0x437, 4), (0x43b, 2), (0x43d, 2), (0x43f, 5), (0x444, 3), (0x447, 4), (0x44b, 7), (0x452, 3),
    (0x455, 4), (0x459, 5), (0x45e, 4), (0x462, 4), (0x466, 3), (0x469, 2), (0x46b, 3), (0x46e, 4),
    (0x472, 5), (0x477, 3), (0x47a, 3), (0x47d, 2), (0x480, 6), (0x486, 4), (0x48a, 4), (0x48e, 4),
    (0x492, 4), (0x496, 2), (0x498, 2), (0x49a, 6), (0x4a0, 4), (0x4a4, 4), (0x4a8, 3), (0x4ab, 2),
    (0x4ad, 4), (0x4b1, 3), (0x4b4, 4), (0x4b8, 2), (0x4ba, 7), (0x4c1, 6), (0x4c7, 2), (0x4c9, 3),
    (0x4cc, 3), (0x4cf, 8), (0x4d7, 3), (0x4da, 3), (0x4dd, 9), (0x4e6, 4), (0x4ea, 5), (0x4ef, 3),
    (0x4f2, 3), (0x4f5, 4), (0x4f9, 2), (0x4fb, 4), (0x4ff, 3), (0x502, 3), (0x505, 4), (0x509, 2),
    (0x50b, 2), (0x50d, 8), (0x515, 2), (0x517, 4), (0x51b, 4), (0x51f, 5), (0x524, 3), (0x527, 4),
    (0x52b, 4), (0x52f, 8), (0x537, 4), (0x53b, 3), (0x53e, 5), (0x543, 2), (0x545, 4), (0x549, 5),
    (0x54e, 2), (0x550, 4), (0x554, 5), (0x559, 3), (0x55c, 5), (0x561, 8), (0x569, 3), (0x56c, 5),
    (0x571, 4), (0x575, 4), (0x579, 5), (0x57e, 2), (0x580, 8), (0x588, 4), (0x58c, 4), (0x590, 3),
    (0x593, 4), (0x597, 4), (0x59b, 4), (0x59f, 4), (0x5a3, 4), (0x5a7, 4), (0x5ab, 4), (0x5af, 6),
    (0x5b5, 5), (0x5ba, 4), (0x5be, 4), (0x5c2, 5), (0x5e0, 4), (0x5e4, 6), (0x5ea, 4), (0x5ee, 4),
    (0x5f2, 6), (0x5f8, 4), (0x5fc, 2), (0x5fe, 2), (0x600, 8), (0x608, 3), (0x60b, 2), (0x60d, 3),
    (0x610, 7), (0x617, 2), (0x620, 5), (0x625, 6), (0x62b, 4), (0x62f, 4), (0x633, 3), (0x636, 2),
    (0x638, 2), (0x63a, 2), (0x63c, 9), (0x645, 4), (0x649, 4), (0x64d, 4), (0x651, 3), (0x654, 2),
    (0x656, 2), (0x658, 4), (0x65c, 2), (0x65e, 4), (0x662, 3), (0x665, 2), (0x667, 2), (0x669, 6),
    (0x66f, 4), (0x673, 8), (0x67b, 2), (0x67d, 2), (0x67f, 5), (0x684, 2), (0x686, 8), (0x68e, 3),
    (0x691, 4), (0x695, 3), (0x698, 5), (0x69d, 5), (0x6a2, 4), (0x6a6, 2), (0x6a8, 2), (0x6aa, 2),
    (0x6ac, 2), (0x6ae, 8), (0x6b6, 5), (0x6bb, 4), (0x6bf, 7), (0x6c6, 3), (0x6c9, 1), (0x6ca, 3),
    (0x6cd, 1), (0x6ce, 2), (0x6d0, 2), (0x6d2, 2), (0x6d4, 2), (0x6d6, 1), (0x6d7, 5), (0x6dc, 4),
    (0x6e0, 2), (0x6e2, 2), (0x6e4, 4), (0x6e8, 2), (0x6ea, 2), (0x6ec, 8), (0x6f4, 5), (0x6f9, 8),
    (0x701, 4), (0x705, 2), (0x707, 9), (0x710, 4), (0x714, 2), (0x716, 4), (0x71a, 8), (0x722, 2),
    (0x724, 5), (0x729, 4), (0x72d, 3), (0x730, 2), (0x732, 2), (0x734, 2), (0x736, 8), (0x73e, 5),
    (0x743, 5), (0x748, 5), (0x74d, 4), (0x751, 5), (0x756, 3), (0x759, 4), (0x75d, 4), (0x761, 4),
    (0x765, 4), (0x769, 4), (0x76d, 5), (0x772, 4), (0x776, 2), (0x778, 2), (0x77a, 2), (0x77c, 4),
    (0x780, 5), (0x785, 4), (0x789, 4), (0x78d, 4), (0x791, 4), (0x795, 4), (0x799, 4), (0x79d, 5),
    (0x7a2, 4), (0x7a6, 4), (0x7aa, 2), (0x7ac, 4), (0x7b0, 4), (0x7b4, 2), (0x7b6, 3), (0x7b9, 2),
    (0x7bb, 6), (0x7c1, 4), (0x7c5, 3), (0x7c8, 2), (0x7ca, 6), (0x7d0, 7), (0x7d7, 4), (0x7db, 2),
    (0x7dd, 9), (0x7e6, 2), (0x7e8, 2), (0x7ea, 5), (0x7ef, 3), (0x7f2, 5), (0x7f7, 5), (0x7fc, 8),
    (0x804, 5), (0x809, 8), (0x811, 4), (0x815, 4), (0x819, 5), (0x81e, 3), (0x821, 5)]
  relocs := [⟨0x5, .pc32, "init_jk", (-4)⟩, ⟨0x68, .pc32, "ipio2", (-4)⟩,
    ⟨0x144, .pc32, ".rodata", 2188⟩, ⟨0x1a7, .plt32, "scalbn", (-4)⟩,
    ⟨0x1b3, .pc32, ".rodata", 2204⟩, ⟨0x1c1, .plt32, "floor", (-4)⟩,
    ⟨0x1d2, .pc32, ".rodata", 2212⟩, ⟨0x1e1, .pc32, ".rodata", 2188⟩,
    ⟨0x29d, .pc32, ".rodata", 1972⟩, ⟨0x2b1, .pc32, ".rodata", 2044⟩,
    ⟨0x2cd, .pc32, ".rodata", 1972⟩, ⟨0x350, .pc32, ".rodata", 1972⟩,
    ⟨0x369, .pc32, ".rodata", 1972⟩, ⟨0x387, .plt32, "scalbn", (-4)⟩,
    ⟨0x39a, .pc32, ".rodata", 2188⟩, ⟨0x44e, .pc32, "ipio2", (-4)⟩, ⟨0x4d3, .pc32, ".rodata", 2196⟩,
    ⟨0x511, .pc32, ".rodata", 1972⟩, ⟨0x520, .plt32, "scalbn", (-4)⟩,
    ⟨0x533, .pc32, ".rodata", 2188⟩, ⟨0x55d, .plt32, "scalbn", (-4)⟩,
    ⟨0x565, .pc32, ".rodata", 2196⟩, ⟨0x584, .pc32, ".rodata", 2188⟩, ⟨0x613, .pc32, "PIo2", (-4)⟩,
    ⟨0x6b2, .pc32, ".rodata", 1804⟩, ⟨0x6f0, .pc32, ".rodata", 1804⟩,
    ⟨0x73a, .pc32, ".rodata", 1804⟩, ⟨0x800, .pc32, ".rodata", 1804⟩,
    ⟨0x80d, .pc32, ".rodata", 1804⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0xc (.node 0x13 (.node 0x2f (.node 0x6c (.node 0xec
    (.node 0x206 (.node 0x40d .nil .nil) (.node 0x636 .nil .nil)) (.node 0x2f0
    (.node 0x509 .nil .nil) (.node 0x722 .nil .nil))) (.node 0x17a (.node 0x27a
    (.node 0x48e .nil .nil) (.node 0x6aa .nil .nil)) (.node 0x36f (.node 0x590 .nil .nil)
    (.node 0x79d .nil .nil)))) (.node 0xb0 (.node 0x136 (.node 0x239 (.node 0x452 .nil .nil)
    (.node 0x669 .nil .nil)) (.node 0x327 (.node 0x549 .nil .nil) (.node 0x761 .nil .nil)))
    (.node 0x1bc (.node 0x2ad (.node 0x4c9 .nil .nil) (.node 0x6dc .nil .nil)) (.node 0x3ba
    (.node 0x5ee .nil .nil) (.node 0x7db .nil .nil))))) (.node 0x4c (.node 0x8a (.node 0x11a
    (.node 0x220 (.node 0x434 .nil .nil) (.node 0x654 .nil .nil)) (.node 0x310
    (.node 0x527 .nil .nil) (.node 0x73e .nil .nil))) (.node 0x199 (.node 0x292
    (.node 0x4ab .nil .nil) (.node 0x6ca .nil .nil)) (.node 0x396 (.node 0x5af .nil .nil)
    (.node 0x7b9 .nil .nil)))) (.node 0xc8 (.node 0x159 (.node 0x258 (.node 0x46e .nil .nil)
    (.node 0x68e .nil .nil)) (.node 0x346 (.node 0x56c .nil .nil) (.node 0x77c .nil .nil)))
    (.node 0x1e5 (.node 0x2d5 (.node 0x4ef .nil .nil) (.node 0x6f9 .nil .nil)) (.node 0x3dc
    (.node 0x60d .nil .nil) (.node 0x7fc .nil .nil)))))) (.node 0x21 (.node 0x3b (.node 0x77
    (.node 0x10e (.node 0x212 (.node 0x41a .nil .nil) (.node 0x645 .nil .nil)) (.node 0x2fe
    (.node 0x517 .nil .nil) (.node 0x730 .nil .nil))) (.node 0x18b (.node 0x287
    (.node 0x49a .nil .nil) (.node 0x6bb .nil .nil)) (.node 0x380 (.node 0x59f .nil .nil)
    (.node 0x7ac .nil .nil)))) (.node 0xba (.node 0x148 (.node 0x24d (.node 0x462 .nil .nil)
    (.node 0x67d .nil .nil)) (.node 0x334 (.node 0x559 .nil .nil) (.node 0x772 .nil .nil)))
    (.node 0x1ce (.node 0x2c4 (.node 0x4da .nil .nil) (.node 0x6e8 .nil .nil)) (.node 0x3c9
    (.node 0x5fe .nil .nil) (.node 0x7ea .nil .nil))))) (.node 0x5c (.node 0xa0 (.node 0x12b
    (.node 0x22b (.node 0x43f .nil .nil) (.node 0x65e .nil .nil)) (.node 0x31b
    (.node 0x53b .nil .nil) (.node 0x751 .nil .nil))) (.node 0x1a6 (.node 0x2a1
    (.node 0x4b8 .nil .nil) (.node 0x6d2 .nil .nil)) (.node 0x3ab (.node 0x5c2 .nil .nil)
    (.node 0x7c8 .nil .nil)))) (.node 0xdd (.node 0x168 (.node 0x26b (.node 0x47d .nil .nil)
    (.node 0x69d .nil .nil)) (.node 0x35c (.node 0x57e .nil .nil) (.node 0x78d .nil .nil)))
    (.node 0x1f7 (.node 0x2e5 (.node 0x4fb .nil .nil) (.node 0x710 .nil .nil)) (.node 0x3ef
    (.node 0x625 .nil .nil) (.node 0x815 .nil .nil))))))) (.node 0x10 (.node 0x17 (.node 0x36
    (.node 0x72 (.node 0x106 (.node 0x20b (.node 0x412 .nil .nil) (.node 0x63a .nil .nil))
    (.node 0x2f5 (.node 0x50d .nil .nil) (.node 0x729 .nil .nil))) (.node 0x182 (.node 0x280
    (.node 0x496 .nil .nil) (.node 0x6ae .nil .nil)) (.node 0x378 (.node 0x597 .nil .nil)
    (.node 0x7a6 .nil .nil)))) (.node 0xb4 (.node 0x13d (.node 0x243 (.node 0x459 .nil .nil)
    (.node 0x673 .nil .nil)) (.node 0x32f (.node 0x550 .nil .nil) (.node 0x769 .nil .nil)))
    (.node 0x1c5 (.node 0x2bb (.node 0x4cf .nil .nil) (.node 0x6e2 .nil .nil)) (.node 0x3c3
    (.node 0x5f8 .nil .nil) (.node 0x7e6 .nil .nil))))) (.node 0x52 (.node 0x94 (.node 0x124
    (.node 0x225 (.node 0x43b .nil .nil) (.node 0x658 .nil .nil)) (.node 0x315
    (.node 0x52f .nil .nil) (.node 0x748 .nil .nil))) (.node 0x19d (.node 0x297
    (.node 0x4b1 .nil .nil) (.node 0x6ce .nil .nil)) (.node 0x3a2 (.node 0x5ba .nil .nil)
    (.node 0x7c1 .nil .nil)))) (.node 0xd0 (.node 0x160 (.node 0x262 (.node 0x477 .nil .nil)
    (.node 0x695 .nil .nil)) (.node 0x354 (.node 0x575 .nil .nil) (.node 0x785 .nil .nil)))
    (.node 0x1ed (.node 0x2de (.node 0x4f5 .nil .nil) (.node 0x705 .nil .nil)) (.node 0x3e5
    (.node 0x617 .nil .nil) (.node 0x809 .nil .nil)))))) (.node 0x28 (.node 0x41 (.node 0x83
    (.node 0x116 (.node 0x218 (.node 0x425 .nil .nil) (.node 0x64d .nil .nil)) (.node 0x307
    (.node 0x51f .nil .nil) (.node 0x734 .nil .nil))) (.node 0x193 (.node 0x28b
    (.node 0x4a4 .nil .nil) (.node 0x6c6 .nil .nil)) (.node 0x38b (.node 0x5a7 .nil .nil)
    (.node 0x7b4 .nil .nil)))) (.node 0xc0 (.node 0x14f (.node 0x252 (.node 0x469 .nil .nil)
    (.node 0x684 .nil .nil)) (.node 0x33d (.node 0x561 .nil .nil) (.node 0x778 .nil .nil)))
    (.node 0x1db (.node 0x2c9 (.node 0x4e6 .nil .nil) (.node 0x6ec .nil .nil)) (.node 0x3d2
    (.node 0x608 .nil .nil) (.node 0x7f2 .nil .nil))))) (.node 0x61 (.node 0xaa (.node 0x130
    (.node 0x22f (.node 0x447 .nil .nil) (.node 0x665 .nil .nil)) (.node 0x322
    (.node 0x543 .nil .nil) (.node 0x759 .nil .nil))) (.node 0x1af (.node 0x2a9
    (.node 0x4c1 .nil .nil) (.node 0x6d6 .nil .nil)) (.node 0x3b3 (.node 0x5e4 .nil .nil)
    (.node 0x7d0 .nil .nil)))) (.node 0xe5 (.node 0x171 (.node 0x273 (.node 0x486 .nil .nil)
    (.node 0x6a6 .nil .nil)) (.node 0x365 (.node 0x588 .nil .nil) (.node 0x795 .nil .nil)))
    (.node 0x1fd (.node 0x2ea (.node 0x502 .nil .nil) (.node 0x716 .nil .nil)) (.node 0x404
    (.node 0x62f .nil .nil) (.node 0x81e .nil .nil)))))))) (.node 0x9 (.node 0xe (.node 0x16
    (.node 0x33 (.node 0x6e (.node 0x100 (.node 0x209 (.node 0x410 .nil .nil)
    (.node 0x638 .nil .nil)) (.node 0x2f3 (.node 0x50b .nil .nil) (.node 0x724 .nil .nil)))
    (.node 0x17e (.node 0x27e (.node 0x492 .nil .nil) (.node 0x6ac .nil .nil)) (.node 0x374
    (.node 0x593 .nil .nil) (.node 0x7a2 .nil .nil)))) (.node 0xb2 (.node 0x138 (.node 0x23d
    (.node 0x455 .nil .nil) (.node 0x66f .nil .nil)) (.node 0x32d (.node 0x54e .nil .nil)
    (.node 0x765 .nil .nil))) (.node 0x1c0 (.node 0x2b5 (.node 0x4cc .nil .nil)
    (.node 0x6e0 .nil .nil)) (.node 0x3bd (.node 0x5f2 .nil .nil) (.node 0x7dd .nil .nil)))))
    (.node 0x4e (.node 0x8c (.node 0x120 (.node 0x223 (.node 0x437 .nil .nil)
    (.node 0x656 .nil .nil)) (.node 0x312 (.node 0x52b .nil .nil) (.node 0x743 .nil .nil)))
    (.node 0x19b (.node 0x294 (.node 0x4ad .nil .nil) (.node 0x6cd .nil .nil)) (.node 0x39e
    (.node 0x5b5 .nil .nil) (.node 0x7bb .nil .nil)))) (.node 0xcd (.node 0x15d (.node 0x25c
    (.node 0x472 .nil .nil) (.node 0x691 .nil .nil)) (.node 0x34c (.node 0x571 .nil .nil)
    (.node 0x780 .nil .nil))) (.node 0x1e9 (.node 0x2d9 (.node 0x4f2 .nil .nil)
    (.node 0x701 .nil .nil)) (.node 0x3e1 (.node 0x610 .nil .nil) (.node 0x804 .nil .nil))))))
    (.node 0x26 (.node 0x3e (.node 0x7b (.node 0x112 (.node 0x215 (.node 0x41f .nil .nil)
    (.node 0x649 .nil .nil)) (.node 0x304 (.node 0x51b .nil .nil) (.node 0x732 .nil .nil)))
    (.node 0x18f (.node 0x289 (.node 0x4a0 .nil .nil) (.node 0x6bf .nil .nil)) (.node 0x386
    (.node 0x5a3 .nil .nil) (.node 0x7b0 .nil .nil)))) (.node 0xbc (.node 0x14b (.node 0x24f
    (.node 0x466 .nil .nil) (.node 0x67f .nil .nil)) (.node 0x33a (.node 0x55c .nil .nil)
    (.node 0x776 .nil .nil))) (.node 0x1d6 (.node 0x2c7 (.node 0x4dd .nil .nil)
    (.node 0x6ea .nil .nil)) (.node 0x3ce (.node 0x600 .nil .nil) (.node 0x7ef .nil .nil)))))
    (.node 0x5e (.node 0xa5 (.node 0x12d (.node 0x22d (.node 0x444 .nil .nil)
    (.node 0x662 .nil .nil)) (.node 0x31e (.node 0x53e .nil .nil) (.node 0x756 .nil .nil)))
    (.node 0x1ab (.node 0x2a5 (.node 0x4ba .nil .nil) (.node 0x6d4 .nil .nil)) (.node 0x3ae
    (.node 0x5e0 .nil .nil) (.node 0x7ca .nil .nil)))) (.node 0xe1 (.node 0x16d (.node 0x26f
    (.node 0x480 .nil .nil) (.node 0x6a2 .nil .nil)) (.node 0x35f (.node 0x580 .nil .nil)
    (.node 0x791 .nil .nil))) (.node 0x1fb (.node 0x2e8 (.node 0x4ff .nil .nil)
    (.node 0x714 .nil .nil)) (.node 0x400 (.node 0x62b .nil .nil) (.node 0x819 .nil .nil)))))))
    (.node 0x12 (.node 0x1a (.node 0x38 (.node 0x74 (.node 0x10a (.node 0x20f
    (.node 0x414 .nil .nil) (.node 0x63c .nil .nil)) (.node 0x2f8 (.node 0x515 .nil .nil)
    (.node 0x72d .nil .nil))) (.node 0x186 (.node 0x284 (.node 0x498 .nil .nil)
    (.node 0x6b6 .nil .nil)) (.node 0x37d (.node 0x59b .nil .nil) (.node 0x7aa .nil .nil))))
    (.node 0xb8 (.node 0x140 (.node 0x249 (.node 0x45e .nil .nil) (.node 0x67b .nil .nil))
    (.node 0x331 (.node 0x554 .nil .nil) (.node 0x76d .nil .nil))) (.node 0x1ca (.node 0x2bf
    (.node 0x4d7 .nil .nil) (.node 0x6e4 .nil .nil)) (.node 0x3c6 (.node 0x5fc .nil .nil)
    (.node 0x7e8 .nil .nil))))) (.node 0x55 (.node 0x99 (.node 0x128 (.node 0x229
    (.node 0x43d .nil .nil) (.node 0x65c .nil .nil)) (.node 0x318 (.node 0x537 .nil .nil)
    (.node 0x74d .nil .nil))) (.node 0x1a2 (.node 0x299 (.node 0x4b4 .nil .nil)
    (.node 0x6d0 .nil .nil)) (.node 0x3a6 (.node 0x5be .nil .nil) (.node 0x7c5 .nil .nil))))
    (.node 0xd8 (.node 0x164 (.node 0x265 (.node 0x47a .nil .nil) (.node 0x698 .nil .nil))
    (.node 0x358 (.node 0x579 .nil .nil) (.node 0x789 .nil .nil))) (.node 0x1f2 (.node 0x2e2
    (.node 0x4f9 .nil .nil) (.node 0x707 .nil .nil)) (.node 0x3e7 (.node 0x620 .nil .nil)
    (.node 0x811 .nil .nil)))))) (.node 0x2b (.node 0x48 (.node 0x85 (.node 0x118 (.node 0x21b
    (.node 0x430 .nil .nil) (.node 0x651 .nil .nil)) (.node 0x30a (.node 0x524 .nil .nil)
    (.node 0x736 .nil .nil))) (.node 0x197 (.node 0x28f (.node 0x4a8 .nil .nil)
    (.node 0x6c9 .nil .nil)) (.node 0x391 (.node 0x5ab .nil .nil) (.node 0x7b6 .nil .nil))))
    (.node 0xc6 (.node 0x154 (.node 0x255 (.node 0x46b .nil .nil) (.node 0x686 .nil .nil))
    (.node 0x343 (.node 0x569 .nil .nil) (.node 0x77a .nil .nil))) (.node 0x1dd (.node 0x2d1
    (.node 0x4ea .nil .nil) (.node 0x6f4 .nil .nil)) (.node 0x3d4 (.node 0x60b .nil .nil)
    (.node 0x7f7 .nil .nil))))) (.node 0x65 (.node 0xae (.node 0x132 (.node 0x235
    (.node 0x44b .nil .nil) (.node 0x667 .nil .nil)) (.node 0x325 (.node 0x545 .nil .nil)
    (.node 0x75d .nil .nil))) (.node 0x1b7 (.node 0x2ab (.node 0x4c7 .nil .nil)
    (.node 0x6d7 .nil .nil)) (.node 0x3b6 (.node 0x5ea .nil .nil) (.node 0x7d7 .nil .nil))))
    (.node 0xea (.node 0x176 (.node 0x278 (.node 0x48a .nil .nil) (.node 0x6a8 .nil .nil))
    (.node 0x36d (.node 0x58c .nil .nil) (.node 0x799 .nil .nil))) (.node 0x201 (.node 0x2ed
    (.node 0x505 .nil .nil) (.node 0x71a .nil .nil)) (.node 0x409 (.node 0x633 .nil .nil)
    (.node 0x821 .nil .nil)))))))))
  firsts := (.node 0x0 (.node 0x9 (.node 0x1d (.node 0x30 (.node 0x50 (.node 0xa8
    (.node 0x121 .nil .nil) (.node 0x19f .nil .nil)) (.node 0xd8 (.node 0x172 .nil .nil)
    (.node 0x1d3 .nil .nil))) (.node 0x8e (.node 0xc3 (.node 0x13d .nil .nil)
    (.node 0x1b6 .nil .nil)) (.node 0xff (.node 0x18b .nil .nil) (.node 0x1ec .nil .nil))))
    (.node 0x45 (.node 0x6c (.node 0xb5 (.node 0x12f .nil .nil) (.node 0x1ae .nil .nil))
    (.node 0xf1 (.node 0x180 .nil .nil) (.node 0x1e3 .nil .nil))) (.node 0x9b (.node 0xd0
    (.node 0x155 .nil .nil) (.node 0x1c4 .nil .nil)) (.node 0x107 (.node 0x194 .nil .nil) .nil))))
    (.node 0x2b (.node 0x37 (.node 0x65 (.node 0xae (.node 0x126 .nil .nil)
    (.node 0x1a2 .nil .nil)) (.node 0xe5 (.node 0x17a .nil .nil) (.node 0x1d7 .nil .nil)))
    (.node 0x92 (.node 0xcb (.node 0x146 .nil .nil) (.node 0x1c0 .nil .nil)) (.node 0x103
    (.node 0x190 .nil .nil) (.node 0x1f3 .nil .nil)))) (.node 0x4a (.node 0x7d (.node 0xbd
    (.node 0x137 .nil .nil) (.node 0x1b2 .nil .nil)) (.node 0xf8 (.node 0x186 .nil .nil)
    (.node 0x1e8 .nil .nil))) (.node 0x9f (.node 0xd4 (.node 0x169 .nil .nil)
    (.node 0x1c7 .nil .nil)) (.node 0x114 (.node 0x19b .nil .nil) .nil))))) (.node 0x12
    (.node 0x28 (.node 0x34 (.node 0x57 (.node 0xaa (.node 0x123 .nil .nil)
    (.node 0x1a1 .nil .nil)) (.node 0xdd (.node 0x174 .nil .nil) (.node 0x1d6 .nil .nil)))
    (.node 0x91 (.node 0xc8 (.node 0x141 .nil .nil) (.node 0x1bd .nil .nil)) (.node 0x101
    (.node 0x18e .nil .nil) (.node 0x1f0 .nil .nil)))) (.node 0x47 (.node 0x71 (.node 0xb9
    (.node 0x130 .nil .nil) (.node 0x1b0 .nil .nil)) (.node 0xf4 (.node 0x182 .nil .nil)
    (.node 0x1e6 .nil .nil))) (.node 0x9e (.node 0xd2 (.node 0x15c .nil .nil)
    (.node 0x1c6 .nil .nil)) (.node 0x10b (.node 0x196 .nil .nil) .nil)))) (.node 0x2e (.node 0x40
    (.node 0x68 (.node 0xb1 (.node 0x128 .nil .nil) (.node 0x1a4 .nil .nil)) (.node 0xed
    (.node 0x17e .nil .nil) (.node 0x1e0 .nil .nil))) (.node 0x99 (.node 0xcf
    (.node 0x14d .nil .nil) (.node 0x1c1 .nil .nil)) (.node 0x106 (.node 0x193 .nil .nil)
    (.node 0x1f7 .nil .nil)))) (.node 0x4c (.node 0x86 (.node 0xc1 (.node 0x13b .nil .nil)
    (.node 0x1b5 .nil .nil)) (.node 0xfc (.node 0x188 .nil .nil) (.node 0x1ea .nil .nil)))
    (.node 0xa5 (.node 0xd6 (.node 0x16c .nil .nil) (.node 0x1ca .nil .nil)) (.node 0x11c
    (.node 0x19d .nil .nil) .nil))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0fbff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 1, 2, 2, 1, 2, 3, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0] (.node [2, 2, 2, 1] (.node [2, 2, 2, 2, 2, 1, 0]
    (.node [2, 1] (.node [3, 1] .nil .nil) (.node [2, 1] .nil .nil)) (.node [2, 3, 2, 2, 1]
    (.node [2, 1] .nil .nil) (.node [2, 4, 1] .nil .nil))) (.node [2, 4, 1] (.node [2, 2, 1, 2, 0]
    (.node [2, 2, 2, 1] .nil .nil) (.node [2, 2, 1, 2, 2, 3, 0] .nil .nil)) (.node [4, 1]
    (.node [2, 4, 1] .nil .nil) (.node [3, 3, 2, 0] .nil .nil)))) (.node [3, 1]
    (.node [2, 2, 1, 3, 3] (.node [2, 3, 2, 0] (.node [2] .nil .nil) (.node [3, 2] .nil .nil))
    (.node [2, 2, 0] (.node [4, 1] .nil .nil) (.node [2, 2, 1] .nil .nil))) (.node [2, 2, 0]
    (.node [4, 1] (.node [2, 2, 2, 2, 3, 2, 1] .nil .nil) (.node [2, 1] .nil .nil))
    (.node [2, 2, 2, 1] (.node [2, 1] .nil .nil) .nil)))) (.node [2, 1, 2]
    (.node [2, 2, 2, 1, 2, 2, 1, 2, 0] (.node [2, 4, 1] (.node [2, 3, 1] (.node [3, 1] .nil .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 2, 2, 2, 3, 2, 2, 0] (.node [2, 3, 2, 3] .nil .nil)
    (.node [2, 2, 2, 2, 3, 3, 1, 3, 1] .nil .nil))) (.node [2, 2, 2, 2, 2, 2, 1]
    (.node [2, 2, 4, 1] (.node [2, 2, 2, 2, 2, 2, 0] .nil .nil) (.node [3] .nil .nil))
    (.node [2, 2, 0] (.node [2, 2, 1] .nil .nil) (.node [2, 1, 1, 0] .nil .nil)))) (.node [3, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 2] (.node [2, 2, 2, 0] .nil .nil)
    (.node [2, 2, 1] .nil .nil)) (.node [2, 2, 1, 0] (.node [2, 1] .nil .nil)
    (.node [3, 2] .nil .nil))) (.node [2, 2, 2, 2, 4, 1] (.node [2, 1] (.node [3, 1, 0] .nil .nil)
    (.node [2, 1, 0] .nil .nil)) (.node [2, 2, 2, 2, 2, 2, 2, 0]
    (.node [3, 2] .nil .nil) .nil))))) (.node [2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2] (.node [1, 2, 0]
    (.node [2, 3, 0] (.node [2, 2, 2, 3, 3, 2, 3, 2, 3, 3, 3, 3, 2, 1] (.node [2, 3, 2, 0]
    (.node [1, 2, 2] .nil .nil) (.node [2] .nil .nil)) (.node [2, 2, 1, 1, 1, 1, 1, 3]
    (.node [2, 2, 2, 2, 2, 0] .nil .nil) (.node [0] .nil .nil))) (.node [1] (.node [2, 2, 1]
    (.node [2, 2, 1, 1, 3] .nil .nil) (.node [2, 2, 0] .nil .nil)) (.node [2, 1]
    (.node [4, 1] .nil .nil) (.node [2, 2, 1] .nil .nil)))) (.node [1, 2, 2]
    (.node [2, 2, 3, 2, 4, 2, 3, 2, 3, 3, 3, 1] (.node [2, 2, 4, 1]
    (.node [2, 2, 2, 2, 2, 2, 0] .nil .nil) (.node [2, 1] .nil .nil)) (.node [2, 2, 1, 0]
    (.node [1, 2, 2, 2] .nil .nil) (.node [4, 1] .nil .nil))) (.node [1] (.node [2, 1]
    (.node [2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 1, 0] .nil .nil) (.node [2] .nil .nil))
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 2, 0] .nil .nil) .nil)))) (.node [3, 1]
    (.node [2, 3, 2, 2, 3] (.node [2, 1, 1, 3] (.node [2, 2, 4, 1]
    (.node [2, 2, 2, 2, 3, 1, 0] .nil .nil) (.node [2, 2, 3, 2, 3, 3, 3, 3, 3, 3] .nil .nil))
    (.node [2, 2, 4, 1] (.node [3, 1] .nil .nil) (.node [2, 4, 1] .nil .nil))) (.node [4, 1]
    (.node [2] (.node [2, 2, 1, 2, 1, 1, 1, 3] .nil .nil) (.node [2, 3, 1] .nil .nil)) (.node [2]
    (.node [0] .nil .nil) (.node [2, 2, 2, 2, 2, 1, 1, 0] .nil .nil)))) (.node [2, 2, 2, 0]
    (.node [2, 2, 2, 1, 2, 2, 4, 1] (.node [2, 1] (.node [2, 2] .nil .nil) (.node [2] .nil .nil))
    (.node [2, 2, 2] (.node [2, 2, 0] .nil .nil) (.node [4, 1] .nil .nil))) (.node [2, 4, 1]
    (.node [2, 1] (.node [2, 3, 3, 3, 1, 2] .nil .nil)
    (.node [2, 2, 2, 2, 3, 3, 1, 3, 1] .nil .nil)) (.node [2, 3, 2, 2, 3]
    (.node [2, 1] .nil .nil) .nil))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81f3c0f9fe (.node 0x6dff81f3c00b77 (.node 0x6dff81f3c04a79 (.node 0x6dff81f3c04b7f
    (.node 0x6dff81f3405b78 (.node 0x6dff81ffc0fb7f (.node 0x6dff81fbc0dfff .nil .nil)
    (.node 0x6dff81ffc00fd6 .nil .nil)) (.node 0x6dff81dfc0fb7f (.node 0x6dff81ffc0fa93 .nil .nil)
    (.node 0x6dff81fec02fd7 .nil .nil))) (.node 0x6dff81ffc0fb7f (.node 0x6dff81ffc0f7ff
    (.node 0x6dff81ff40fb7b .nil .nil) (.node 0x6dff81ffc02fd2 .nil .nil)) (.node 0x6dff81ffc0fbff
    (.node 0x6dff81ffc02fd6 .nil .nil) (.node 0x6dff81fec00fd6 .nil .nil))))
    (.node 0x6dff81f3405bff (.node 0x6dff81fec0fbff (.node 0x6dff81bfc0fb7f
    (.node 0x6dff81fb40db78 .nil .nil) (.node 0x6dff81ff402fd3 .nil .nil)) (.node 0x6dff81ffc0faff
    (.node 0x6dff81ffc07fd7 .nil .nil) (.node 0x6dff81fec00fd6 .nil .nil)))
    (.node 0x6dff81ffc0fb7f (.node 0x6dff81ffc0fb7f (.node 0x6dff81fbc0f938 .nil .nil)
    (.node 0x6dff81ffc00fd6 .nil .nil)) (.node 0x6dff81fbc0f17d
    (.node 0x6dff81ffc02fd6 .nil .nil) .nil)))) (.node 0x6dff81f3c04b7f (.node 0x6dff81f3404b78
    (.node 0x6dff81ffc0fbff (.node 0x6dff81ffc0fb7d (.node 0x6dff81fbc0dffa .nil .nil)
    (.node 0x6dff81ffc00fd6 .nil .nil)) (.node 0x6dff81f6c0f939 (.node 0x6dff81ff407fd7 .nil .nil)
    (.node 0x6dff81fc402fd7 .nil .nil))) (.node 0x6dff81ffc0fa7e (.node 0x6dff81ffc0feff
    (.node 0x6dff81fcc0f810 .nil .nil) (.node 0x6dff81ffc02fd7 .nil .nil)) (.node 0x6dff81fbc0f07c
    (.node 0x6dff81ffc80fd6 .nil .nil) (.node 0x6dff81ffc00fd6 .nil .nil))))
    (.node 0x6dff81f3405bfa (.node 0x6dff81ffc0fa7c (.node 0x6dff81ffc0fa7e
    (.node 0x6dff81ff40db7e .nil .nil) (.node 0x6dff81ff402fd2 .nil .nil)) (.node 0x6dff81ffc0fb7e
    (.node 0x6dff81ffc07fd6 .nil .nil) (.node 0x6dff81fec00fd6 .nil .nil)))
    (.node 0x6dff81ffc0fb7c (.node 0x6dff81ffc0fb7f (.node 0x6dff81ffc0fb7e .nil .nil)
    (.node 0x6dff81ffc00fd6 .nil .nil)) (.node 0x6dff81fbc0fdff
    (.node 0x6dff81ffc00fd7 .nil .nil) .nil))))) (.node 0x6dff81f3c04a78 (.node 0x6dff81f3c04a78
    (.node 0x6dff81f3c04b7f (.node 0x6dff81fcc0faff (.node 0x6dff81efc0fb7f
    (.node 0x6dff81fbc0dffa .nil .nil) (.node 0x6dff81ffc00fd6 .nil .nil)) (.node 0x6dff81ff40fb7f
    (.node 0x6dff81ffc07a92 .nil .nil) (.node 0x6dff81fec02fd7 .nil .nil)))
    (.node 0x6dff81ffc8fb7f (.node 0x6dff81ffc0feff (.node 0x6dff81ff40fb7f .nil .nil)
    (.node 0x6dff81ff402fd2 .nil .nil)) (.node 0x6dff81ffc0fbfe (.node 0x6dff81ffc02fd7 .nil .nil)
    (.node 0x6dff81fec00fd6 .nil .nil)))) (.node 0x6dff81f3405bfa (.node 0x6dff81f6c0f939
    (.node 0x6dff81ffc0fa7f (.node 0x6dff81fb40fb78 .nil .nil) (.node 0x6dff81ff402fd3 .nil .nil))
    (.node 0x6dff81ffc0fb7e (.node 0x6dff81ffc07fd6 .nil .nil)
    (.node 0x6dff81fec00fd6 .nil .nil))) (.node 0x6dff81ffc8fb7d (.node 0x6dff81ffc0fb7f
    (.node 0x6dff81fdc0fb7e .nil .nil) (.node 0x6dff81ffc00fd6 .nil .nil)) (.node 0x6dff81fbc0f17c
    (.node 0x6dff81fec02e92 .nil .nil) .nil)))) (.node 0x6dff81f3c04b7f (.node 0x6dff81f3405bff
    (.node 0x6dff81ffc0fb7f (.node 0x6dff81ffc0fb7d (.node 0x6dff81fbc0dffa .nil .nil)
    (.node 0x6dff81ffc00fd6 .nil .nil)) (.node 0x6dff81ffc0fbff (.node 0x6dff81ffc07fd7 .nil .nil)
    (.node 0x6dff81fec02fd7 .nil .nil))) (.node 0x6dff81ffc0fb7f (.node 0x6dff81ffc0fa7f
    (.node 0x6dff81ff40fb7f .nil .nil) (.node 0x6dff81ffc02fd7 .nil .nil)) (.node 0x6dff81fbc0f17d
    (.node 0x6dff81ffc00fd6 .nil .nil) (.node 0x6dff81fdc00fd6 .nil .nil))))
    (.node 0x6dff81f3405bfa (.node 0x6dff81ffc0fbfd (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ff40fb7b .nil .nil) (.node 0x6dff81ffc02fd2 .nil .nil)) (.node 0x6dff81ffc0fbff
    (.node 0x6dff81ffc07fd6 .nil .nil) (.node 0x6dff81fec00fd6 .nil .nil)))
    (.node 0x6dff81ffc0fb7f (.node 0x6dff81ffc0fb7f (.node 0x6dff81ffc0fa93 .nil .nil)
    (.node 0x6dff81fc402fd7 .nil .nil)) (.node 0x6dff81fb40dfff
    (.node 0x6dff81ffc00fd7 .nil .nil) .nil))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b122 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 503) (movsdXmmM64Effect (π.pc code 503) 8 2 (.rip (π.rel32 code 27))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 503) (ForAllInputs (DataLoadPre (π.pc code 503) (fun s => AddrMode.addr (.rip (π.rel32 code 27)) s ((π.pc code 503) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 503) 8 2 (.rip (π.rel32 code 27))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 504) (movR64M64Effect (π.pc code 504) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 504) (ForAllInputs (DataLoadPre (π.pc code 504) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 504) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 504) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 505) (xorpdXmmM128Effect (π.pc code 505) 8 0 (.rip (π.rel32 code 28))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 60) (.exec (π.pc code 505) (ForAllInputs (DataAlignedLoadPre (π.pc code 505) (fun s => AddrMode.addr (.rip (π.rel32 code 28)) s ((π.pc code 505) + BitVec.ofNat 64 8)) 16 16)) (xorpdXmmM128Effect (π.pc code 505) 8 0 (.rip (π.rel32 code 28))) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 61) (.out (π.pc code 506) (unpcklpdXmmXmmEffect (π.pc code 506) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[55, 55]
    (.letOp (n := 62) (.exec (π.pc code 506) (fun s => s.RIP = (π.pc code 506)) (unpcklpdXmmXmmEffect (π.pc code 506) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[55, 55]
    (.letOp (n := 63) (.out (π.pc code 507) (xorpdXmmXmmEffect (π.pc code 507) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2] []) (.reg (.xmm 1))) #v[24, 61]
    (.letOp (n := 64) (.exec (π.pc code 507) (fun s => s.RIP = (π.pc code 507)) (xorpdXmmXmmEffect (π.pc code 507) 4 1 2) (Reg.operands [.xmm 1, .xmm 2] [])) #v[24, 61]
    (.letOp (n := 65) (.exec (π.pc code 508) (ForAllInputs (DataStorePre (π.pc code 508) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 508) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 508) 5 0 (.base 0 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 0] [])) #v[59, 57]
    (.letOp (n := 66) (.exec (π.pc code 509) (ForAllInputs (DataStorePre (π.pc code 509) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 509) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 509) 3 1 (.base 0 .none)) (Reg.operands [.xmm 1, .gpr 0] [])) #v[63, 57]
    (.terminate (.br ⟨.local 98, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b121 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 499) (movR64M64Effect (π.pc code 499) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 499) (ForAllInputs (DataLoadPre (π.pc code 499) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 499) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 499) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 500) (ForAllInputs (DataStorePre (π.pc code 500) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 500) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 500) 3 1 (.base 0 .none)) (Reg.operands [.xmm 1, .gpr 0] [])) #v[24, 55]
    (.letOp (n := 58) (.exec (π.pc code 501) (ForAllInputs (DataStorePre (π.pc code 501) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 501) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 501) 5 0 (.base 0 (.d8 0x10))) (Reg.operands [.xmm 0, .gpr 0] [])) #v[23, 55]
    (.terminate (.br ⟨.local 98, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b120 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 496) (movapdXmmM128Effect (π.pc code 496) 9 1 (.sib 4 none 0 (.d32 0x140))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 496) (ForAllInputs (DataAlignedLoadPre (π.pc code 496) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x140)) s ((π.pc code 496) + BitVec.ofNat 64 9)) 16 16)) (movapdXmmM128Effect (π.pc code 496) 9 1 (.sib 4 none 0 (.d32 0x140))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 497) (testR32R32Effect (π.pc code 497) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 58) (.exec (π.pc code 497) (fun s => s.RIP = (π.pc code 497)) (testR32R32Effect (π.pc code 497) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 122, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 121, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b119 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 492) (addsdXmmM64Effect (π.pc code 492) 6 0 (.sib 8 (some 7) 3 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.mxcsr))) #v[23, 39, 8, 7]
    (.letOp (n := 56) (.out (π.pc code 492) (addsdXmmM64Effect (π.pc code 492) 6 0 (.sib 8 (some 7) 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.xmm 0))) #v[23, 39, 8, 7]
    (.letOp (n := 57) (.exec (π.pc code 492) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 492) (fun s => AddrMode.addr (.sib 8 (some 7) 3 .none) s ((π.pc code 492) + BitVec.ofNat 64 6)) 8))) (addsdXmmM64Effect (π.pc code 492) 6 0 (.sib 8 (some 7) 3 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 8, .gpr 7] [])) #v[23, 39, 8, 7]
    (.letOp (n := 58) (.out (π.pc code 493) (addsdXmmM64Effect (π.pc code 493) 7 0 (.sib 8 (some 7) 3 (.d8 0xf8))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.mxcsr))) #v[56, 55, 8, 7]
    (.letOp (n := 59) (.out (π.pc code 493) (addsdXmmM64Effect (π.pc code 493) 7 0 (.sib 8 (some 7) 3 (.d8 0xf8))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.xmm 0))) #v[56, 55, 8, 7]
    (.letOp (n := 60) (.exec (π.pc code 493) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 493) (fun s => AddrMode.addr (.sib 8 (some 7) 3 (.d8 0xf8)) s ((π.pc code 493) + BitVec.ofNat 64 7)) 8))) (addsdXmmM64Effect (π.pc code 493) 7 0 (.sib 8 (some 7) 3 (.d8 0xf8))) (Reg.operands [.xmm 0, .mxcsr, .gpr 8, .gpr 7] [])) #v[56, 55, 8, 7]
    (.letOp (n := 61) (.out (π.pc code 494) (subR64Imm8Effect (π.pc code 494) 7 0x2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 494) (fun s => s.RIP = (π.pc code 494)) (subR64Imm8Effect (π.pc code 494) 7 0x2) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 118, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b118 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 490) (cmpR32Imm8Effect (π.pc code 490) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.out (π.pc code 490) (cmpR32Imm8Effect (π.pc code 490) 3 7 0x1) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[7]
    (.letOp (n := 57) (.out (π.pc code 490) (cmpR32Imm8Effect (π.pc code 490) 3 7 0x1) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 490) (fun s => s.RIP = (π.pc code 490)) (cmpR32Imm8Effect (π.pc code 490) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 120, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 119, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b117 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 488) (addsdXmmM64Effect (π.pc code 488) 6 0 (.sib 8 (some 7) 3 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.mxcsr))) #v[23, 39, 8, 7]
    (.letOp (n := 56) (.out (π.pc code 488) (addsdXmmM64Effect (π.pc code 488) 6 0 (.sib 8 (some 7) 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 8, .gpr 7] []) (.reg (.xmm 0))) #v[23, 39, 8, 7]
    (.letOp (n := 57) (.exec (π.pc code 488) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 488) (fun s => AddrMode.addr (.sib 8 (some 7) 3 .none) s ((π.pc code 488) + BitVec.ofNat 64 6)) 8))) (addsdXmmM64Effect (π.pc code 488) 6 0 (.sib 8 (some 7) 3 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 8, .gpr 7] [])) #v[23, 39, 8, 7]
    (.letOp (n := 58) (.out (π.pc code 489) (subR64Imm8Effect (π.pc code 489) 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 489) (fun s => s.RIP = (π.pc code 489)) (subR64Imm8Effect (π.pc code 489) 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 118, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b116 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 486) (cmpR32Imm8Effect (π.pc code 486) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.out (π.pc code 486) (cmpR32Imm8Effect (π.pc code 486) 3 7 0x1) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[7]
    (.letOp (n := 57) (.out (π.pc code 486) (cmpR32Imm8Effect (π.pc code 486) 3 7 0x1) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 486) (fun s => s.RIP = (π.pc code 486)) (cmpR32Imm8Effect (π.pc code 486) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 120, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 117, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b115 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 483) (pxorXmmXmmEffect (π.pc code 483) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 483) (fun s => s.RIP = (π.pc code 483)) (pxorXmmXmmEffect (π.pc code 483) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 484) (testR8Imm8Effect (π.pc code 484) 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 484) (fun s => s.RIP = (π.pc code 484)) (testR8Imm8Effect (π.pc code 484) 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 118, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 116, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 57), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b114 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 480) (subR64Imm8Effect (π.pc code 480) 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 480) (fun s => s.RIP = (π.pc code 480)) (subR64Imm8Effect (π.pc code 480) 0 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 481) (cmpR32Imm8Effect (π.pc code 481) 4 13 0x1) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 58) (.out (π.pc code 481) (cmpR32Imm8Effect (π.pc code 481) 4 13 0x1) (EffectPart.reads (.flag .SF) [.gpr 13] []) (.flag .SF)) #v[13]
    (.letOp (n := 59) (.out (π.pc code 481) (cmpR32Imm8Effect (π.pc code 481) 4 13 0x1) (EffectPart.reads (.flag .OF) [.gpr 13] []) (.flag .OF)) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 481) (fun s => s.RIP = (π.pc code 481)) (cmpR32Imm8Effect (π.pc code 481) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 113, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 115, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b113 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 471) (movsdXmmM64Effect (π.pc code 471) 4 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 471) (ForAllInputs (DataLoadPre (π.pc code 471) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 471) + BitVec.ofNat 64 4)) 8)) (movsdXmmM64Effect (π.pc code 471) 4 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 472) (movsdXmmM64Effect (π.pc code 472) 5 2 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 2)) [.gpr 0] []) (.reg (.xmm 2))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 472) (ForAllInputs (DataLoadPre (π.pc code 472) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 472) + BitVec.ofNat 64 5)) 8)) (movsdXmmM64Effect (π.pc code 472) 5 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 473) (subR32Imm8Effect (π.pc code 473) 4 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 473) (fun s => s.RIP = (π.pc code 473)) (subR32Imm8Effect (π.pc code 473) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 474) (movapdXmmXmmEffect (π.pc code 474) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 474) (fun s => s.RIP = (π.pc code 474)) (movapdXmmXmmEffect (π.pc code 474) 4 1 0) (Reg.operands [.xmm 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 475) (addsdXmmXmmEffect (π.pc code 475) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[61, 57, 39]
    (.letOp (n := 64) (.out (π.pc code 475) (addsdXmmXmmEffect (π.pc code 475) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[61, 57, 39]
    (.letOp (n := 65) (.exec (π.pc code 475) (FpMasked (fun s => s.RIP = (π.pc code 475))) (addsdXmmXmmEffect (π.pc code 475) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[61, 57, 39]
    (.letOp (n := 66) (.out (π.pc code 476) (subsdXmmXmmEffect (π.pc code 476) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 64, 63]
    (.letOp (n := 67) (.out (π.pc code 476) (subsdXmmXmmEffect (π.pc code 476) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 64, 63]
    (.letOp (n := 68) (.exec (π.pc code 476) (FpMasked (fun s => s.RIP = (π.pc code 476))) (subsdXmmXmmEffect (π.pc code 476) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 64, 63]
    (.letOp (n := 69) (.exec (π.pc code 477) (ForAllInputs (DataStorePre (π.pc code 477) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 477) + BitVec.ofNat 64 4)) 8)) (movsdM64XmmEffect (π.pc code 477) 4 1 (.base 0 .none)) (Reg.operands [.xmm 1, .gpr 0] [])) #v[64, 0]
    (.letOp (n := 70) (.out (π.pc code 478) (addsdXmmXmmEffect (π.pc code 478) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[67, 57, 66]
    (.letOp (n := 71) (.out (π.pc code 478) (addsdXmmXmmEffect (π.pc code 478) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[67, 57, 66]
    (.letOp (n := 72) (.exec (π.pc code 478) (FpMasked (fun s => s.RIP = (π.pc code 478))) (addsdXmmXmmEffect (π.pc code 478) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[67, 57, 66]
    (.letOp (n := 73) (.exec (π.pc code 479) (ForAllInputs (DataStorePre (π.pc code 479) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 479) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 479) 5 0 (.base 0 (.d8 0x8))) (Reg.operands [.xmm 0, .gpr 0] [])) #v[71, 0]
    (.terminate (.br ⟨.local 114, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 59), (22, 22), (23, 71), (24, 64), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

@[cfg_block] noncomputable def b112 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 114, RegMap.args (entryMap (live 112)) 55⟩)

@[cfg_block] noncomputable def b111 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 467) (subR64Imm8Effect (π.pc code 467) 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 467) (fun s => s.RIP = (π.pc code 467)) (subR64Imm8Effect (π.pc code 467) 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 468) (testR32R32Effect (π.pc code 468) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 58) (.out (π.pc code 468) (testR32R32Effect (π.pc code 468) 2 6 6) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 6] []) (.flag .SF)) #v[6, 6]
    (.letOp (n := 59) (.out (π.pc code 468) (testR32R32Effect (π.pc code 468) 2 6 6) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 6] []) (.flag .OF)) #v[6, 6]
    (.letOp (n := 60) (.exec (π.pc code 468) (fun s => s.RIP = (π.pc code 468)) (testR32R32Effect (π.pc code 468) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 110, RegMap.args [(0, 0), (1, 1), (2, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 112, RegMap.args [(0, 0), (1, 1), (2, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b110 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 458) (movsdXmmM64Effect (π.pc code 458) 4 0 (.base 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 2] []) (.reg (.xmm 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 458) (ForAllInputs (DataLoadPre (π.pc code 458) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 458) + BitVec.ofNat 64 4)) 8)) (movsdXmmM64Effect (π.pc code 458) 4 0 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 459) (movsdXmmM64Effect (π.pc code 459) 5 2 (.base 2 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 2)) [.gpr 2] []) (.reg (.xmm 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 459) (ForAllInputs (DataLoadPre (π.pc code 459) (fun s => AddrMode.addr (.base 2 (.d8 0x8)) s ((π.pc code 459) + BitVec.ofNat 64 5)) 8)) (movsdXmmM64Effect (π.pc code 459) 5 2 (.base 2 (.d8 0x8))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 460) (subR32Imm8Effect (π.pc code 460) 3 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 460) (fun s => s.RIP = (π.pc code 460)) (subR32Imm8Effect (π.pc code 460) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 461) (movapdXmmXmmEffect (π.pc code 461) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 461) (fun s => s.RIP = (π.pc code 461)) (movapdXmmXmmEffect (π.pc code 461) 4 1 0) (Reg.operands [.xmm 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 462) (addsdXmmXmmEffect (π.pc code 462) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[61, 57, 39]
    (.letOp (n := 64) (.out (π.pc code 462) (addsdXmmXmmEffect (π.pc code 462) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[61, 57, 39]
    (.letOp (n := 65) (.exec (π.pc code 462) (FpMasked (fun s => s.RIP = (π.pc code 462))) (addsdXmmXmmEffect (π.pc code 462) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[61, 57, 39]
    (.letOp (n := 66) (.out (π.pc code 463) (subsdXmmXmmEffect (π.pc code 463) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 64, 63]
    (.letOp (n := 67) (.out (π.pc code 463) (subsdXmmXmmEffect (π.pc code 463) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 64, 63]
    (.letOp (n := 68) (.exec (π.pc code 463) (FpMasked (fun s => s.RIP = (π.pc code 463))) (subsdXmmXmmEffect (π.pc code 463) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 64, 63]
    (.letOp (n := 69) (.exec (π.pc code 464) (ForAllInputs (DataStorePre (π.pc code 464) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 464) + BitVec.ofNat 64 4)) 8)) (movsdM64XmmEffect (π.pc code 464) 4 1 (.base 2 .none)) (Reg.operands [.xmm 1, .gpr 2] [])) #v[64, 2]
    (.letOp (n := 70) (.out (π.pc code 465) (addsdXmmXmmEffect (π.pc code 465) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[67, 57, 66]
    (.letOp (n := 71) (.out (π.pc code 465) (addsdXmmXmmEffect (π.pc code 465) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[67, 57, 66]
    (.letOp (n := 72) (.exec (π.pc code 465) (FpMasked (fun s => s.RIP = (π.pc code 465))) (addsdXmmXmmEffect (π.pc code 465) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[67, 57, 66]
    (.letOp (n := 73) (.exec (π.pc code 466) (ForAllInputs (DataStorePre (π.pc code 466) (fun s => AddrMode.addr (.base 2 (.d8 0x8)) s ((π.pc code 466) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 466) 5 0 (.base 2 (.d8 0x8))) (Reg.operands [.xmm 0, .gpr 2] [])) #v[71, 2]
    (.terminate (.br ⟨.local 111, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 71), (24, 64), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

@[cfg_block] noncomputable def b109 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 455) (movR64M64Effect (π.pc code 455) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 455) (ForAllInputs (DataLoadPre (π.pc code 455) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 455) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 455) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 456) (ForAllInputs (DataStorePre (π.pc code 456) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 456) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 456) 5 0 (.base 0 (.d8 0x8))) (Reg.operands [.xmm 0, .gpr 0] [])) #v[23, 55]
    (.terminate (.br ⟨.local 98, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b108 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 454) (xorpdXmmM128Effect (π.pc code 454) 8 0 (.rip (π.rel32 code 26))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 454) (ForAllInputs (DataAlignedLoadPre (π.pc code 454) (fun s => AddrMode.addr (.rip (π.rel32 code 26)) s ((π.pc code 454) + BitVec.ofNat 64 8)) 16 16)) (xorpdXmmM128Effect (π.pc code 454) 8 0 (.rip (π.rel32 code 26))) (Reg.operands [.xmm 0] [])) #v[23]
    (.terminate (.br ⟨.local 109, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b107 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 452) (testR32R32Effect (π.pc code 452) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 452) (fun s => s.RIP = (π.pc code 452)) (testR32R32Effect (π.pc code 452) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 109, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 108, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b106 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 449) (addR64Imm8Effect (π.pc code 449) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 449) (fun s => s.RIP = (π.pc code 449)) (addR64Imm8Effect (π.pc code 449) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 450) (cmpR32R32Effect (π.pc code 450) 3 13 0) (EffectPart.reads (.flag .SF) [.gpr 13, .gpr 0] []) (.flag .SF)) #v[13, 55]
    (.letOp (n := 58) (.out (π.pc code 450) (cmpR32R32Effect (π.pc code 450) 3 13 0) (EffectPart.reads (.flag .OF) [.gpr 13, .gpr 0] []) (.flag .OF)) #v[13, 55]
    (.letOp (n := 59) (.exec (π.pc code 450) (fun s => s.RIP = (π.pc code 450)) (cmpR32R32Effect (π.pc code 450) 3 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 55]
    (.letOp (n := 60) (.pure (condOp 13)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 105, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (20, 57), (21, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 107, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (20, 57), (21, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b105 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 448) (addsdXmmM64Effect (π.pc code 448) 5 0 (.sib 2 (some 0) 3 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 2, .gpr 0] []) (.reg (.mxcsr))) #v[23, 39, 2, 0]
    (.letOp (n := 56) (.out (π.pc code 448) (addsdXmmM64Effect (π.pc code 448) 5 0 (.sib 2 (some 0) 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 2, .gpr 0] []) (.reg (.xmm 0))) #v[23, 39, 2, 0]
    (.letOp (n := 57) (.exec (π.pc code 448) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 448) (fun s => AddrMode.addr (.sib 2 (some 0) 3 .none) s ((π.pc code 448) + BitVec.ofNat 64 5)) 8))) (addsdXmmM64Effect (π.pc code 448) 5 0 (.sib 2 (some 0) 3 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 2, .gpr 0] [])) #v[23, 39, 2, 0]
    (.terminate (.br ⟨.local 106, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b104 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 445) (pxorXmmXmmEffect (π.pc code 445) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 445) (fun s => s.RIP = (π.pc code 445)) (pxorXmmXmmEffect (π.pc code 445) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.out (π.pc code 446) (leaR64Effect (π.pc code 446) 0 (.sib 4 none 0 (.d32 0x140))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 446) (fun s => s.RIP = (π.pc code 446)) (leaR64Effect (π.pc code 446) 0 (.sib 4 none 0 (.d32 0x140))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 100, RegMap.args [(0, 57), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b103 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 438) (movR64M64Effect (π.pc code 438) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 438) (ForAllInputs (DataLoadPre (π.pc code 438) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 438) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 438) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 439) (leaR64Effect (π.pc code 439) 2 (.sib 4 none 0 (.d32 0x140))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 439) (fun s => s.RIP = (π.pc code 439)) (leaR64Effect (π.pc code 439) 2 (.sib 4 none 0 (.d32 0x140))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 440) (ForAllInputs (DataStorePre (π.pc code 440) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 440) + BitVec.ofNat 64 4)) 8)) (movsdM64XmmEffect (π.pc code 440) 4 0 (.base 0 .none)) (Reg.operands [.xmm 0, .gpr 0] [])) #v[23, 55]
    (.letOp (n := 60) (.out (π.pc code 441) (xorR32R32Effect (π.pc code 441) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 441) (fun s => s.RIP = (π.pc code 441)) (xorR32R32Effect (π.pc code 441) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 442) (movsdXmmM64Effect (π.pc code 442) 9 0 (.sib 4 none 0 (.d32 0x140))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 442) (ForAllInputs (DataLoadPre (π.pc code 442) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0x140)) s ((π.pc code 442) + BitVec.ofNat 64 9)) 8)) (movsdXmmM64Effect (π.pc code 442) 9 0 (.sib 4 none 0 (.d32 0x140))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 443) (subsdXmmXmmEffect (π.pc code 443) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[62, 24, 39]
    (.letOp (n := 65) (.out (π.pc code 443) (subsdXmmXmmEffect (π.pc code 443) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[62, 24, 39]
    (.letOp (n := 66) (.exec (π.pc code 443) (FpMasked (fun s => s.RIP = (π.pc code 443))) (subsdXmmXmmEffect (π.pc code 443) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[62, 24, 39]
    (.terminate (.br ⟨.local 106, RegMap.args [(0, 60), (1, 1), (2, 57), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 65), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b102 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 437) (xorpdXmmM128Effect (π.pc code 437) 8 0 (.rip (π.rel32 code 25))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 437) (ForAllInputs (DataAlignedLoadPre (π.pc code 437) (fun s => AddrMode.addr (.rip (π.rel32 code 25)) s ((π.pc code 437) + BitVec.ofNat 64 8)) 16 16)) (xorpdXmmM128Effect (π.pc code 437) 8 0 (.rip (π.rel32 code 25))) (Reg.operands [.xmm 0] [])) #v[23]
    (.terminate (.br ⟨.local 103, RegMap.args [(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b101 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 434) (movapdXmmXmmEffect (π.pc code 434) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 56) (.exec (π.pc code 434) (fun s => s.RIP = (π.pc code 434)) (movapdXmmXmmEffect (π.pc code 434) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 57) (.out (π.pc code 435) (testR32R32Effect (π.pc code 435) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 58) (.exec (π.pc code 435) (fun s => s.RIP = (π.pc code 435)) (testR32R32Effect (π.pc code 435) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 103, RegMap.args [(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 102, RegMap.args [(1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b100 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 432) (testR32R32Effect (π.pc code 432) 2 7 7) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 7] []) (.flag .SF)) #v[7, 7]
    (.letOp (n := 56) (.exec (π.pc code 432) (fun s => s.RIP = (π.pc code 432)) (testR32R32Effect (π.pc code 432) 2 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 99, RegMap.args [(0, 0), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (20, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 101, RegMap.args [(0, 0), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (20, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b99 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 430) (addsdXmmM64Effect (π.pc code 430) 5 1 (.sib 0 (some 7) 3 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 0, .gpr 7] []) (.reg (.mxcsr))) #v[24, 39, 0, 7]
    (.letOp (n := 56) (.out (π.pc code 430) (addsdXmmM64Effect (π.pc code 430) 5 1 (.sib 0 (some 7) 3 .none)) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 0, .gpr 7] []) (.reg (.xmm 1))) #v[24, 39, 0, 7]
    (.letOp (n := 57) (.exec (π.pc code 430) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 430) (fun s => AddrMode.addr (.sib 0 (some 7) 3 .none) s ((π.pc code 430) + BitVec.ofNat 64 5)) 8))) (addsdXmmM64Effect (π.pc code 430) 5 1 (.sib 0 (some 7) 3 .none)) (Reg.operands [.xmm 1, .mxcsr, .gpr 0, .gpr 7] [])) #v[24, 39, 0, 7]
    (.letOp (n := 58) (.out (π.pc code 431) (subR64Imm8Effect (π.pc code 431) 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 431) (fun s => s.RIP = (π.pc code 431)) (subR64Imm8Effect (π.pc code 431) 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 100, RegMap.args [(0, 0), (1, 1), (4, 4), (6, 6), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b98 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 420) (addR64Imm32Effect (π.pc code 420) 4 0x288) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 420) (fun s => s.RIP = (π.pc code 420)) (addR64Imm32Effect (π.pc code 420) 4 0x288) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 421) (movR32R32Effect (π.pc code 421) 3 0 9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 9] []) (.reg (.gpr 0))) #v[9]
    (.letOp (n := 58) (.exec (π.pc code 421) (fun s => s.RIP = (π.pc code 421)) (movR32R32Effect (π.pc code 421) 3 0 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 59) (.out (π.pc code 422) (popR64Effect (π.pc code 422) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 422) (popR64Effect (π.pc code 422) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 422) (ForAllInputs (DataPopPre (π.pc code 422))) (popR64Effect (π.pc code 422) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 423) (andR32Imm8Effect (π.pc code 423) 3 0 0x7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 423) (fun s => s.RIP = (π.pc code 423)) (andR32Imm8Effect (π.pc code 423) 3 0 0x7) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 64) (.out (π.pc code 424) (popR64Effect (π.pc code 424) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 65) (.out (π.pc code 424) (popR64Effect (π.pc code 424) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 66) (.exec (π.pc code 424) (ForAllInputs (DataPopPre (π.pc code 424))) (popR64Effect (π.pc code 424) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 67) (.out (π.pc code 425) (popR64Effect (π.pc code 425) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[65]
    (.letOp (n := 68) (.out (π.pc code 425) (popR64Effect (π.pc code 425) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 425) (ForAllInputs (DataPopPre (π.pc code 425))) (popR64Effect (π.pc code 425) 2 12) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 70) (.out (π.pc code 426) (popR64Effect (π.pc code 426) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[68]
    (.letOp (n := 71) (.out (π.pc code 426) (popR64Effect (π.pc code 426) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[68]
    (.letOp (n := 72) (.exec (π.pc code 426) (ForAllInputs (DataPopPre (π.pc code 426))) (popR64Effect (π.pc code 426) 2 13) (Reg.operands [.gpr 4] [])) #v[68]
    (.letOp (n := 73) (.out (π.pc code 427) (popR64Effect (π.pc code 427) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[71]
    (.letOp (n := 74) (.out (π.pc code 427) (popR64Effect (π.pc code 427) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[71]
    (.letOp (n := 75) (.exec (π.pc code 427) (ForAllInputs (DataPopPre (π.pc code 427))) (popR64Effect (π.pc code 427) 2 14) (Reg.operands [.gpr 4] [])) #v[71]
    (.letOp (n := 76) (.out (π.pc code 428) (popR64Effect (π.pc code 428) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[74]
    (.letOp (n := 77) (.out (π.pc code 428) (popR64Effect (π.pc code 428) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[74]
    (.letOp (n := 78) (.exec (π.pc code 428) (ForAllInputs (DataPopPre (π.pc code 428))) (popR64Effect (π.pc code 428) 2 15) (Reg.operands [.gpr 4] [])) #v[74]
    (.letOp (n := 79) (.out (π.pc code 429) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[77]
    (.letOp (n := 80) (.out (π.pc code 429) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[77]
    (.letOp (n := 81) (.exec (π.pc code 429) (ForAllInputs (DataRetPre (π.pc code 429))) (retEffect) (Reg.operands [.gpr 4] [])) #v[77]
    (.terminate (.ret (RegMap.args [(0, 62), (1, 1), (2, 2), (3, 59), (4, 80), (5, 64), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (13, 70), (14, 73), (15, 76), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82) (some ⟨79, by decide⟩)))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b97 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 418) (movR64M64Effect (π.pc code 418) 0 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 418) (ForAllInputs (DataLoadPre (π.pc code 418) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 418) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 418) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 419) (ForAllInputs (DataStorePre (π.pc code 419) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 419) + BitVec.ofNat 64 4)) 8)) (movsdM64XmmEffect (π.pc code 419) 4 0 (.base 0 .none)) (Reg.operands [.xmm 0, .gpr 0] [])) #v[23, 55]
    (.terminate (.br ⟨.local 98, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b96 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 417) (xorpdXmmM128Effect (π.pc code 417) 8 0 (.rip (π.rel32 code 24))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 417) (ForAllInputs (DataAlignedLoadPre (π.pc code 417) (fun s => AddrMode.addr (.rip (π.rel32 code 24)) s ((π.pc code 417) + BitVec.ofNat 64 8)) 16 16)) (xorpdXmmM128Effect (π.pc code 417) 8 0 (.rip (π.rel32 code 24))) (Reg.operands [.xmm 0] [])) #v[23]
    (.terminate (.br ⟨.local 97, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b95 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 415) (testR32R32Effect (π.pc code 415) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 415) (fun s => s.RIP = (π.pc code 415)) (testR32R32Effect (π.pc code 415) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 97, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 96, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b94 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 413) (testR32R32Effect (π.pc code 413) 2 7 7) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 7] []) (.flag .SF)) #v[7, 7]
    (.letOp (n := 56) (.exec (π.pc code 413) (fun s => s.RIP = (π.pc code 413)) (testR32R32Effect (π.pc code 413) 2 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 93, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 95, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b93 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 411) (addsdXmmM64Effect (π.pc code 411) 5 0 (.sib 0 (some 7) 3 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 0, .gpr 7] []) (.reg (.mxcsr))) #v[23, 39, 0, 7]
    (.letOp (n := 56) (.out (π.pc code 411) (addsdXmmM64Effect (π.pc code 411) 5 0 (.sib 0 (some 7) 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 0, .gpr 7] []) (.reg (.xmm 0))) #v[23, 39, 0, 7]
    (.letOp (n := 57) (.exec (π.pc code 411) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 411) (fun s => AddrMode.addr (.sib 0 (some 7) 3 .none) s ((π.pc code 411) + BitVec.ofNat 64 5)) 8))) (addsdXmmM64Effect (π.pc code 411) 5 0 (.sib 0 (some 7) 3 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 0, .gpr 7] [])) #v[23, 39, 0, 7]
    (.letOp (n := 58) (.out (π.pc code 412) (subR64Imm8Effect (π.pc code 412) 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 412) (fun s => s.RIP = (π.pc code 412)) (subR64Imm8Effect (π.pc code 412) 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 94, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b92 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 406) (leaR64Effect (π.pc code 406) 8 (.sib 4 none 0 (.d32 0x140))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 406) (fun s => s.RIP = (π.pc code 406)) (leaR64Effect (π.pc code 406) 8 (.sib 4 none 0 (.d32 0x140))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 407) (movR32R32Effect (π.pc code 407) 3 6 13) (EffectPart.reads (.reg (.gpr 6)) [.gpr 13] []) (.reg (.gpr 6))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 407) (fun s => s.RIP = (π.pc code 407)) (movR32R32Effect (π.pc code 407) 3 6 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 408) (leaR64Effect (π.pc code 408) 0 (.sib 8 (some 10) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 10] []) (.reg (.gpr 0))) #v[55, 10]
    (.letOp (n := 60) (.exec (π.pc code 408) (fun s => s.RIP = (π.pc code 408)) (leaR64Effect (π.pc code 408) 0 (.sib 8 (some 10) 0 .none)) (Reg.operands [.gpr 8, .gpr 10] [])) #v[55, 10]
    (.letOp (n := 61) (.out (π.pc code 409) (movR64R64Effect (π.pc code 409) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 409) (fun s => s.RIP = (π.pc code 409)) (movR64R64Effect (π.pc code 409) 2 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.terminate (.br ⟨.local 111, RegMap.args [(0, 59), (1, 1), (2, 61), (4, 4), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b91 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 404) (cmpMImm8Effect (π.pc code 404) 5 32 (.sib 4 none 0 (.d8 0x40)) 0x3) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 404) (ForAllInputs (DataLoadPre (π.pc code 404) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 404) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 404) 5 32 (.sib 4 none 0 (.d8 0x40)) 0x3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 98, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 92, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b90 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 98, RegMap.args (entryMap (live 90)) 55⟩)

@[cfg_block] noncomputable def b89 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 400) (pxorXmmXmmEffect (π.pc code 400) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 400) (fun s => s.RIP = (π.pc code 400)) (pxorXmmXmmEffect (π.pc code 400) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 401) (leaR64Effect (π.pc code 401) 0 (.sib 4 none 0 (.d32 0x140))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 401) (fun s => s.RIP = (π.pc code 401)) (leaR64Effect (π.pc code 401) 0 (.sib 4 none 0 (.d32 0x140))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.pure (condOp 4)) #v[19]
    (.terminate (.condBr (Fin.last 59) ⟨.local 94, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 19), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 90, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 19), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b88 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 398) (testR32R32Effect (π.pc code 398) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 398) (testR32R32Effect (π.pc code 398) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 398) (testR32R32Effect (π.pc code 398) 2 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 398) (fun s => s.RIP = (π.pc code 398)) (testR32R32Effect (π.pc code 398) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 104, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 89, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b87 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 395) (movR32M32LowEffect (π.pc code 395) 0 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 395) (ForAllInputs (DataLoadPre (π.pc code 395) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 395) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 395) 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 396) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x2) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 396) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x2) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[55]
    (.letOp (n := 59) (.out (π.pc code 396) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x2) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 396) (fun s => s.RIP = (π.pc code 396)) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 91, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 88, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b86 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 392) (xorR32R32Effect (π.pc code 392) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 392) (fun s => s.RIP = (π.pc code 392)) (xorR32R32Effect (π.pc code 392) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 393) (pxorXmmXmmEffect (π.pc code 393) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 58) (.exec (π.pc code 393) (fun s => s.RIP = (π.pc code 393)) (pxorXmmXmmEffect (π.pc code 393) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.terminate (.br ⟨.local 82, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b85 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 390) (testR32R32Effect (π.pc code 390) 3 8 8) (EffectPart.reads (.flag .SF) [.gpr 8, .gpr 8] []) (.flag .SF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 390) (fun s => s.RIP = (π.pc code 390)) (testR32R32Effect (π.pc code 390) 3 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 87, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 86, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b84 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 386) (ForAllInputs (DataStorePre (π.pc code 386) (fun s => AddrMode.addr (.sib 4 (some 2) 3 (.d32 0x140)) s ((π.pc code 386) + BitVec.ofNat 64 9)) 8)) (movsdM64XmmEffect (π.pc code 386) 9 1 (.sib 4 (some 2) 3 (.d32 0x140))) (Reg.operands [.xmm 1, .gpr 4, .gpr 2] [])) #v[24, 4, 2]
    (.letOp (n := 56) (.out (π.pc code 387) (subR32Imm8Effect (π.pc code 387) 4 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 57) (.exec (π.pc code 387) (fun s => s.RIP = (π.pc code 387)) (subR32Imm8Effect (π.pc code 387) 4 8 0x1) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 58) (.out (π.pc code 388) (addR64Imm8Effect (π.pc code 388) 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 388) (fun s => s.RIP = (π.pc code 388)) (addR64Imm8Effect (π.pc code 388) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.out (π.pc code 389) (subR64Imm8Effect (π.pc code 389) 12 0x8) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 61) (.exec (π.pc code 389) (fun s => s.RIP = (π.pc code 389)) (subR64Imm8Effect (π.pc code 389) 12 0x8) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 85, RegMap.args [(1, 1), (2, 58), (4, 4), (6, 6), (7, 7), (8, 56), (9, 9), (10, 10), (11, 11), (12, 60), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b83 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 384) (cmpR32R32Effect (π.pc code 384) 2 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[0, 2]
    (.letOp (n := 56) (.out (π.pc code 384) (cmpR32R32Effect (π.pc code 384) 2 0 2) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 2] []) (.flag .SF)) #v[0, 2]
    (.letOp (n := 57) (.out (π.pc code 384) (cmpR32R32Effect (π.pc code 384) 2 0 2) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 2] []) (.flag .OF)) #v[0, 2]
    (.letOp (n := 58) (.exec (π.pc code 384) (fun s => s.RIP = (π.pc code 384)) (cmpR32R32Effect (π.pc code 384) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 81, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 84, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b82 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 382) (cmpR32R32Effect (π.pc code 382) 3 14 0) (EffectPart.reads (.flag .SF) [.gpr 14, .gpr 0] []) (.flag .SF)) #v[14, 0]
    (.letOp (n := 56) (.out (π.pc code 382) (cmpR32R32Effect (π.pc code 382) 3 14 0) (EffectPart.reads (.flag .OF) [.gpr 14, .gpr 0] []) (.flag .OF)) #v[14, 0]
    (.letOp (n := 57) (.exec (π.pc code 382) (fun s => s.RIP = (π.pc code 382)) (cmpR32R32Effect (π.pc code 382) 3 14 0) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 58) (.pure (condOp 12)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 84, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 83, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b81 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 378) (movsdXmmM64Effect (π.pc code 378) 5 0 (.sib 6 (some 0) 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 6, .gpr 0] []) (.reg (.xmm 0))) #v[6, 0]
    (.letOp (n := 56) (.exec (π.pc code 378) (ForAllInputs (DataLoadPre (π.pc code 378) (fun s => AddrMode.addr (.sib 6 (some 0) 3 .none) s ((π.pc code 378) + BitVec.ofNat 64 5)) 8)) (movsdXmmM64Effect (π.pc code 378) 5 0 (.sib 6 (some 0) 3 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 0]
    (.letOp (n := 57) (.out (π.pc code 379) (mulsdXmmM64Effect (π.pc code 379) 6 0 (.sib 12 (some 0) 3 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 12, .gpr 0] []) (.reg (.mxcsr))) #v[55, 39, 12, 0]
    (.letOp (n := 58) (.out (π.pc code 379) (mulsdXmmM64Effect (π.pc code 379) 6 0 (.sib 12 (some 0) 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 12, .gpr 0] []) (.reg (.xmm 0))) #v[55, 39, 12, 0]
    (.letOp (n := 59) (.exec (π.pc code 379) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 379) (fun s => AddrMode.addr (.sib 12 (some 0) 3 .none) s ((π.pc code 379) + BitVec.ofNat 64 6)) 8))) (mulsdXmmM64Effect (π.pc code 379) 6 0 (.sib 12 (some 0) 3 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 12, .gpr 0] [])) #v[55, 39, 12, 0]
    (.letOp (n := 60) (.out (π.pc code 380) (addR64Imm8Effect (π.pc code 380) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 380) (fun s => s.RIP = (π.pc code 380)) (addR64Imm8Effect (π.pc code 380) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.out (π.pc code 381) (addsdXmmXmmEffect (π.pc code 381) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 58, 57]
    (.letOp (n := 63) (.out (π.pc code 381) (addsdXmmXmmEffect (π.pc code 381) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 58, 57]
    (.letOp (n := 64) (.exec (π.pc code 381) (FpMasked (fun s => s.RIP = (π.pc code 381))) (addsdXmmXmmEffect (π.pc code 381) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 58, 57]
    (.terminate (.br ⟨.local 82, RegMap.args [(0, 60), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 58), (24, 63), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b80 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 372) (leaR64Effect (π.pc code 372) 10 (.abs (some 7) 3 0x0)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 7] []) (.reg (.gpr 10))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 372) (fun s => s.RIP = (π.pc code 372)) (leaR64Effect (π.pc code 372) 10 (.abs (some 7) 3 0x0)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 373) (movR32R32Effect (π.pc code 373) 3 8 13) (EffectPart.reads (.reg (.gpr 8)) [.gpr 13] []) (.reg (.gpr 8))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 373) (fun s => s.RIP = (π.pc code 373)) (movR32R32Effect (π.pc code 373) 3 8 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 374) (xorR32R32Effect (π.pc code 374) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 374) (fun s => s.RIP = (π.pc code 374)) (xorR32R32Effect (π.pc code 374) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 375) (addR64R64Effect (π.pc code 375) 12 10) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 10] []) (.reg (.gpr 12))) #v[12, 55]
    (.letOp (n := 62) (.exec (π.pc code 375) (fun s => s.RIP = (π.pc code 375)) (addR64R64Effect (π.pc code 375) 12 10) (Reg.operands [.gpr 12, .gpr 10] [])) #v[12, 55]
    (.letOp (n := 63) (.out (π.pc code 376) (leaR64Effect (π.pc code 376) 6 (.rip (π.rel32 code 23))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 376) (fun s => s.RIP = (π.pc code 376)) (leaR64Effect (π.pc code 376) 6 (.rip (π.rel32 code 23))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 85, RegMap.args [(1, 1), (2, 59), (4, 4), (6, 63), (7, 7), (8, 57), (9, 9), (10, 55), (11, 11), (12, 61), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b79 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 370) (testR32R32Effect (π.pc code 370) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 370) (fun s => s.RIP = (π.pc code 370)) (testR32R32Effect (π.pc code 370) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 78, RegMap.args [(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 80, RegMap.args [(0, 0), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b78 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 364) (pxorXmmXmmEffect (π.pc code 364) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 364) (fun s => s.RIP = (π.pc code 364)) (pxorXmmXmmEffect (π.pc code 364) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 365) (cvtsi2sdXmmM32Effect (π.pc code 365) 6 0 (.sib 15 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 15, .gpr 0] []) (.reg (.mxcsr))) #v[55, 39, 15, 0]
    (.letOp (n := 58) (.out (π.pc code 365) (cvtsi2sdXmmM32Effect (π.pc code 365) 6 0 (.sib 15 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 15, .gpr 0] []) (.reg (.xmm 0))) #v[55, 39, 15, 0]
    (.letOp (n := 59) (.exec (π.pc code 365) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 365) (fun s => AddrMode.addr (.sib 15 (some 0) 2 .none) s ((π.pc code 365) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (π.pc code 365) 6 0 (.sib 15 (some 0) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 15, .gpr 0] [])) #v[55, 39, 15, 0]
    (.letOp (n := 60) (.out (π.pc code 366) (mulsdXmmXmmEffect (π.pc code 366) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[58, 24, 57]
    (.letOp (n := 61) (.out (π.pc code 366) (mulsdXmmXmmEffect (π.pc code 366) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[58, 24, 57]
    (.letOp (n := 62) (.exec (π.pc code 366) (FpMasked (fun s => s.RIP = (π.pc code 366))) (mulsdXmmXmmEffect (π.pc code 366) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[58, 24, 57]
    (.letOp (n := 63) (.out (π.pc code 367) (mulsdXmmXmmEffect (π.pc code 367) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[24, 25, 60]
    (.letOp (n := 64) (.out (π.pc code 367) (mulsdXmmXmmEffect (π.pc code 367) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[24, 25, 60]
    (.letOp (n := 65) (.exec (π.pc code 367) (FpMasked (fun s => s.RIP = (π.pc code 367))) (mulsdXmmXmmEffect (π.pc code 367) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[24, 25, 60]
    (.letOp (n := 66) (.exec (π.pc code 368) (ForAllInputs (DataStorePre (π.pc code 368) (fun s => AddrMode.addr (.sib 12 (some 0) 3 .none) s ((π.pc code 368) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 368) 6 0 (.sib 12 (some 0) 3 .none)) (Reg.operands [.xmm 0, .gpr 12, .gpr 0] [])) #v[61, 12, 0]
    (.letOp (n := 67) (.out (π.pc code 369) (subR64Imm8Effect (π.pc code 369) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 68) (.exec (π.pc code 369) (fun s => s.RIP = (π.pc code 369)) (subR64Imm8Effect (π.pc code 369) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 79, RegMap.args [(0, 67), (1, 1), (4, 4), (7, 7), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b77 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 361) (cvttsd2siR32XmmEffect (π.pc code 361) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 361) (cvttsd2siR32XmmEffect (π.pc code 361) 4 0 0) (EffectPart.reads (.reg (.gpr 0)) [.xmm 0, .mxcsr] []) (.reg (.gpr 0))) #v[23, 39]
    (.letOp (n := 57) (.exec (π.pc code 361) (FpMasked (fun s => s.RIP = (π.pc code 361))) (cvttsd2siR32XmmEffect (π.pc code 361) 4 0 0) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.letOp (n := 58) (.exec (π.pc code 362) (ForAllInputs (DataStorePre (π.pc code 362) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x50)) s ((π.pc code 362) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 362) 0 (.sib 4 (some 2) 2 (.d8 0x50))) (Reg.operands [.gpr 0, .gpr 4, .gpr 2] [])) #v[56, 4, 2]
    (.terminate (.br ⟨.local 72, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b76 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 348) (movsdXmmM64Effect (π.pc code 348) 8 2 (.rip (π.rel32 code 22))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 348) (ForAllInputs (DataLoadPre (π.pc code 348) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 348) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 348) 8 2 (.rip (π.rel32 code 22))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 349) (pxorXmmXmmEffect (π.pc code 349) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 58) (.exec (π.pc code 349) (fun s => s.RIP = (π.pc code 349)) (pxorXmmXmmEffect (π.pc code 349) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 59) (.out (π.pc code 350) (addR32Imm8Effect (π.pc code 350) 4 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 350) (fun s => s.RIP = (π.pc code 350)) (addR32Imm8Effect (π.pc code 350) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 351) (addR32Imm8Effect (π.pc code 351) 3 6 0x18) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 351) (fun s => s.RIP = (π.pc code 351)) (addR32Imm8Effect (π.pc code 351) 3 6 0x18) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 63) (.out (π.pc code 352) (mulsdXmmXmmEffect (π.pc code 352) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 64) (.out (π.pc code 352) (mulsdXmmXmmEffect (π.pc code 352) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[55, 23, 39]
    (.letOp (n := 65) (.exec (π.pc code 352) (FpMasked (fun s => s.RIP = (π.pc code 352))) (mulsdXmmXmmEffect (π.pc code 352) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 66) (.out (π.pc code 353) (cvttsd2siR32XmmEffect (π.pc code 353) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[64, 63]
    (.letOp (n := 67) (.out (π.pc code 353) (cvttsd2siR32XmmEffect (π.pc code 353) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.xmm 2, .mxcsr] []) (.reg (.gpr 0))) #v[64, 63]
    (.letOp (n := 68) (.exec (π.pc code 353) (FpMasked (fun s => s.RIP = (π.pc code 353))) (cvttsd2siR32XmmEffect (π.pc code 353) 4 0 2) (Reg.operands [.xmm 2, .mxcsr] [])) #v[64, 63]
    (.letOp (n := 69) (.out (π.pc code 354) (cvtsi2sdXmmR32Effect (π.pc code 354) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .gpr 0, .mxcsr] []) (.reg (.mxcsr))) #v[57, 67, 66]
    (.letOp (n := 70) (.out (π.pc code 354) (cvtsi2sdXmmR32Effect (π.pc code 354) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .gpr 0, .mxcsr] []) (.reg (.xmm 1))) #v[57, 67, 66]
    (.letOp (n := 71) (.exec (π.pc code 354) (FpMasked (fun s => s.RIP = (π.pc code 354))) (cvtsi2sdXmmR32Effect (π.pc code 354) 4 1 0) (Reg.operands [.xmm 1, .gpr 0, .mxcsr] [])) #v[57, 67, 66]
    (.letOp (n := 72) (.out (π.pc code 355) (mulsdXmmXmmEffect (π.pc code 355) 4 1 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[70, 26, 69]
    (.letOp (n := 73) (.out (π.pc code 355) (mulsdXmmXmmEffect (π.pc code 355) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.xmm 1))) #v[70, 26, 69]
    (.letOp (n := 74) (.exec (π.pc code 355) (FpMasked (fun s => s.RIP = (π.pc code 355))) (mulsdXmmXmmEffect (π.pc code 355) 4 1 3) (Reg.operands [.xmm 1, .xmm 3, .mxcsr] [])) #v[70, 26, 69]
    (.letOp (n := 75) (.out (π.pc code 356) (subsdXmmXmmEffect (π.pc code 356) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 73, 72]
    (.letOp (n := 76) (.out (π.pc code 356) (subsdXmmXmmEffect (π.pc code 356) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 73, 72]
    (.letOp (n := 77) (.exec (π.pc code 356) (FpMasked (fun s => s.RIP = (π.pc code 356))) (subsdXmmXmmEffect (π.pc code 356) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 73, 72]
    (.letOp (n := 78) (.out (π.pc code 357) (unpcklpdXmmXmmEffect (π.pc code 357) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2] []) (.reg (.xmm 0))) #v[76, 64]
    (.letOp (n := 79) (.exec (π.pc code 357) (fun s => s.RIP = (π.pc code 357)) (unpcklpdXmmXmmEffect (π.pc code 357) 4 0 2) (Reg.operands [.xmm 0, .xmm 2] [])) #v[76, 64]
    (.letOp (n := 80) (.out (π.pc code 358) (cvttpd2dqXmmXmmEffect (π.pc code 358) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[78, 75]
    (.letOp (n := 81) (.out (π.pc code 358) (cvttpd2dqXmmXmmEffect (π.pc code 358) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[78, 75]
    (.letOp (n := 82) (.exec (π.pc code 358) (FpMasked (fun s => s.RIP = (π.pc code 358))) (cvttpd2dqXmmXmmEffect (π.pc code 358) 4 0 0) (Reg.operands [.xmm 0, .mxcsr] [])) #v[78, 75]
    (.letOp (n := 83) (.exec (π.pc code 359) (ForAllInputs (DataStorePre (π.pc code 359) (fun s => AddrMode.addr (.sib 4 (some 2) 2 (.d8 0x50)) s ((π.pc code 359) + BitVec.ofNat 64 6)) 8)) (movqM64XmmEffect (π.pc code 359) 6 0 (.sib 4 (some 2) 2 (.d8 0x50))) (Reg.operands [.xmm 0, .gpr 4, .gpr 2] [])) #v[81, 4, 2]
    (.terminate (.br ⟨.local 72, RegMap.args [(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (8, 8), (9, 9), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 81), (24, 73), (25, 64), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b75 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 341) (movsdXmmM64Effect (π.pc code 341) 8 3 (.rip (π.rel32 code 21))) (EffectPart.reads (.reg (.xmm 3)) [] []) (.reg (.xmm 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 341) (ForAllInputs (DataLoadPre (π.pc code 341) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 341) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 341) 8 3 (.rip (π.rel32 code 21))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 342) (movR32M32LowEffect (π.pc code 342) 6 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 342) (ForAllInputs (DataLoadPre (π.pc code 342) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 342) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 342) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 343) (movR32M32Effect (π.pc code 343) 9 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 343) (ForAllInputs (DataLoadPre (π.pc code 343) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 343) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 343) 9 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 344) (movR32M32LowEffect (π.pc code 344) 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 344) (ForAllInputs (DataLoadPre (π.pc code 344) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 344) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 344) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 345) (comisdXmmXmmEffect (π.pc code 345) 4 0 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[23, 55, 39]
    (.letOp (n := 64) (.out (π.pc code 345) (comisdXmmXmmEffect (π.pc code 345) 4 0 3) (EffectPart.reads (.flag .CF) [.xmm 0, .xmm 3, .mxcsr] []) (.flag .CF)) #v[23, 55, 39]
    (.letOp (n := 65) (.exec (π.pc code 345) (FpMasked (fun s => s.RIP = (π.pc code 345))) (comisdXmmXmmEffect (π.pc code 345) 4 0 3) (Reg.operands [.xmm 0, .xmm 3, .mxcsr] [])) #v[23, 55, 39]
    (.letOp (n := 66) (.out (π.pc code 346) (movR64M64Effect (π.pc code 346) 2 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 346) (ForAllInputs (DataLoadPre (π.pc code 346) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 346) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 346) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.pure (condOp 2)) #v[64]
    (.terminate (.condBr (Fin.last 68) ⟨.local 77, RegMap.args [(1, 61), (2, 66), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 76, RegMap.args [(1, 61), (2, 66), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b74 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 333) (movR32R32Effect (π.pc code 333) 2 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 333) (fun s => s.RIP = (π.pc code 333)) (movR32R32Effect (π.pc code 333) 2 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 334) (movapdXmmXmmEffect (π.pc code 334) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 334) (fun s => s.RIP = (π.pc code 334)) (movapdXmmXmmEffect (π.pc code 334) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 59) (.exec (π.pc code 335) (ForAllInputs (DataStorePre (π.pc code 335) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 335) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 335) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 60) (.out (π.pc code 336) (negR32Effect (π.pc code 336) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 336) (fun s => s.RIP = (π.pc code 336)) (negR32Effect (π.pc code 336) 2 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 337) (ForAllInputs (DataStorePre (π.pc code 337) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 337) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 337) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 63) (.exec (π.pc code 338) (ForAllInputs (DataStorePre (π.pc code 338) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 338) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 338) 9 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 64) (.exec (π.pc code 339) (ForAllInputs (DataStorePre (π.pc code 339) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 339) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 339) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 65) (.out (π.pc code 340) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 341)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 340) (ForAllInputs (DataPushPre (π.pc code 340))) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 341)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 341⟩) #v[]
    (.terminate (.call ⟨.fn "scalbn", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 75, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b73 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 326) (movsxdR64R32Effect (π.pc code 326) 3 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 326) (fun s => s.RIP = (π.pc code 326)) (movsxdR64R32Effect (π.pc code 326) 3 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 327) (movR32M32Effect (π.pc code 327) 9 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 327) (ForAllInputs (DataLoadPre (π.pc code 327) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 327) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 327) 9 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 328) (movR32M32LowEffect (π.pc code 328) 1 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 328) (ForAllInputs (DataLoadPre (π.pc code 328) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 328) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 328) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 329) (movsdXmmM64Effect (π.pc code 329) 8 2 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 329) (ForAllInputs (DataLoadPre (π.pc code 329) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 329) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 329) 8 2 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 330) (movapdXmmXmmEffect (π.pc code 330) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 64) (.exec (π.pc code 330) (fun s => s.RIP = (π.pc code 330)) (movapdXmmXmmEffect (π.pc code 330) 4 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 65) (.out (π.pc code 331) (movR64R64Effect (π.pc code 331) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 331) (fun s => s.RIP = (π.pc code 331)) (movR64R64Effect (π.pc code 331) 0 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.terminate (.br ⟨.local 79, RegMap.args [(0, 65), (1, 59), (4, 4), (7, 55), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 63), (25, 61), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b72 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 321) (movsdXmmM64Effect (π.pc code 321) 8 0 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 321) (ForAllInputs (DataLoadPre (π.pc code 321) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 321) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 321) 8 0 (.rip (π.rel32 code 17))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 322) (movR32R32Effect (π.pc code 322) 2 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 322) (fun s => s.RIP = (π.pc code 322)) (movR32R32Effect (π.pc code 322) 2 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.exec (π.pc code 323) (ForAllInputs (DataStorePre (π.pc code 323) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 323) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 323) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 60) (.exec (π.pc code 324) (ForAllInputs (DataStorePre (π.pc code 324) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 324) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 324) 9 (.sib 4 none 0 .none)) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 61) (.out (π.pc code 325) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 326)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 325) (ForAllInputs (DataPushPre (π.pc code 325))) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 326)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 326⟩) #v[]
    (.terminate (.call ⟨.fn "scalbn", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 73, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 317) (movR32M32LowEffect (π.pc code 317) 2 (.base 0 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 317) (ForAllInputs (DataLoadPre (π.pc code 317) (fun s => AddrMode.addr (.base 0 (.d8 0xfc)) s ((π.pc code 317) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 317) 2 (.base 0 (.d8 0xfc))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 318) (subR64Imm8Effect (π.pc code 318) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 318) (fun s => s.RIP = (π.pc code 318)) (subR64Imm8Effect (π.pc code 318) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 319) (testR32R32Effect (π.pc code 319) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 319) (fun s => s.RIP = (π.pc code 319)) (testR32R32Effect (π.pc code 319) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 70, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 72, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 315) (subR32Imm8Effect (π.pc code 315) 4 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 315) (fun s => s.RIP = (π.pc code 315)) (subR32Imm8Effect (π.pc code 315) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 316) (subR32Imm8Effect (π.pc code 316) 3 6 0x18) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 316) (fun s => s.RIP = (π.pc code 316)) (subR32Imm8Effect (π.pc code 316) 3 6 0x18) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 71, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 311) (movR32R32Effect (π.pc code 311) 3 13 8) (EffectPart.reads (.reg (.gpr 13)) [.gpr 8] []) (.reg (.gpr 13))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 311) (fun s => s.RIP = (π.pc code 311)) (movR32R32Effect (π.pc code 311) 3 13 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 312) (subR32Imm8Effect (π.pc code 312) 3 6 0x18) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 312) (fun s => s.RIP = (π.pc code 312)) (subR32Imm8Effect (π.pc code 312) 3 6 0x18) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 313) (leaR64Effect (π.pc code 313) 0 (.sib 15 (some 2) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15, .gpr 2] []) (.reg (.gpr 0))) #v[15, 2]
    (.letOp (n := 60) (.exec (π.pc code 313) (fun s => s.RIP = (π.pc code 313)) (leaR64Effect (π.pc code 313) 0 (.sib 15 (some 2) 2 .none)) (Reg.operands [.gpr 15, .gpr 2] [])) #v[15, 2]
    (.terminate (.br ⟨.local 71, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b68 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 304) (movsxdR64R32Effect (π.pc code 304) 3 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 304) (fun s => s.RIP = (π.pc code 304)) (movsxdR64R32Effect (π.pc code 304) 3 2 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 305) (movsdXmmM64Effect (π.pc code 305) 8 3 (.rip (π.rel32 code 16))) (EffectPart.reads (.reg (.xmm 3)) [] []) (.reg (.xmm 3))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 305) (ForAllInputs (DataLoadPre (π.pc code 305) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 305) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 305) 8 3 (.rip (π.rel32 code 16))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 306) (movR64R64Effect (π.pc code 306) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 306) (fun s => s.RIP = (π.pc code 306)) (movR64R64Effect (π.pc code 306) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 307) (movR32R32Effect (π.pc code 307) 3 1 13) (EffectPart.reads (.reg (.gpr 1)) [.gpr 13] []) (.reg (.gpr 1))) #v[13]
    (.letOp (n := 62) (.exec (π.pc code 307) (fun s => s.RIP = (π.pc code 307)) (movR32R32Effect (π.pc code 307) 3 1 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 63) (.out (π.pc code 308) (movsdXmmM64Effect (π.pc code 308) 9 0 (.sib 4 (some 2) 3 (.d32 0x1e0))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4, .gpr 2] []) (.reg (.xmm 0))) #v[4, 55]
    (.letOp (n := 64) (.exec (π.pc code 308) (ForAllInputs (DataLoadPre (π.pc code 308) (fun s => AddrMode.addr (.sib 4 (some 2) 3 (.d32 0x1e0)) s ((π.pc code 308) + BitVec.ofNat 64 9)) 8)) (movsdXmmM64Effect (π.pc code 308) 9 0 (.sib 4 (some 2) 3 (.d32 0x1e0))) (Reg.operands [.gpr 4, .gpr 2] [])) #v[4, 55]
    (.letOp (n := 65) (.out (π.pc code 309) (leaR64Effect (π.pc code 309) 0 (.sib 12 (some 2) 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12, .gpr 2] []) (.reg (.gpr 0))) #v[12, 55]
    (.letOp (n := 66) (.exec (π.pc code 309) (fun s => s.RIP = (π.pc code 309)) (leaR64Effect (π.pc code 309) 0 (.sib 12 (some 2) 3 .none)) (Reg.operands [.gpr 12, .gpr 2] [])) #v[12, 55]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 65), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 63), (24, 24), (25, 25), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 303) (movR32R32Effect (π.pc code 303) 3 13 8) (EffectPart.reads (.reg (.gpr 13)) [.gpr 8] []) (.reg (.gpr 13))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 303) (fun s => s.RIP = (π.pc code 303)) (movR32R32Effect (π.pc code 303) 3 13 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 68, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 296) (pxorXmmXmmEffect (π.pc code 296) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 296) (fun s => s.RIP = (π.pc code 296)) (pxorXmmXmmEffect (π.pc code 296) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 297) (movR64R64Effect (π.pc code 297) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 297) (fun s => s.RIP = (π.pc code 297)) (movR64R64Effect (π.pc code 297) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 298) (pxorXmmXmmEffect (π.pc code 298) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 298) (fun s => s.RIP = (π.pc code 298)) (pxorXmmXmmEffect (π.pc code 298) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 61) (.out (π.pc code 299) (xorR32R32Effect (π.pc code 299) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 299) (fun s => s.RIP = (π.pc code 299)) (xorR32R32Effect (π.pc code 299) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 300) (cvtsi2sdXmmM32Effect (π.pc code 300) 7 0 (.sib 9 (some 1) 2 (.d8 0xfc))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 9, .gpr 1] []) (.reg (.mxcsr))) #v[55, 39, 9, 1]
    (.letOp (n := 64) (.out (π.pc code 300) (cvtsi2sdXmmM32Effect (π.pc code 300) 7 0 (.sib 9 (some 1) 2 (.d8 0xfc))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 9, .gpr 1] []) (.reg (.xmm 0))) #v[55, 39, 9, 1]
    (.letOp (n := 65) (.exec (π.pc code 300) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 300) (fun s => AddrMode.addr (.sib 9 (some 1) 2 (.d8 0xfc)) s ((π.pc code 300) + BitVec.ofNat 64 7)) 4))) (cvtsi2sdXmmM32Effect (π.pc code 300) 7 0 (.sib 9 (some 1) 2 (.d8 0xfc))) (Reg.operands [.xmm 0, .mxcsr, .gpr 9, .gpr 1] [])) #v[55, 39, 9, 1]
    (.letOp (n := 66) (.exec (π.pc code 301) (ForAllInputs (DataStorePre (π.pc code 301) (fun s => AddrMode.addr (.sib 7 (some 10) 3 .none) s ((π.pc code 301) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 301) 6 0 (.sib 7 (some 10) 3 .none)) (Reg.operands [.xmm 0, .gpr 7, .gpr 10] [])) #v[64, 7, 10]
    (.terminate (.br ⟨.local 63, RegMap.args [(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 64), (24, 59), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 294) (cmpR32R32Effect (π.pc code 294) 3 8 1) (EffectPart.reads (.flag .SF) [.gpr 8, .gpr 1] []) (.flag .SF)) #v[8, 1]
    (.letOp (n := 56) (.out (π.pc code 294) (cmpR32R32Effect (π.pc code 294) 3 8 1) (EffectPart.reads (.flag .OF) [.gpr 8, .gpr 1] []) (.flag .OF)) #v[8, 1]
    (.letOp (n := 57) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (cmpR32R32Effect (π.pc code 294) 3 8 1) (Reg.operands [.gpr 8, .gpr 1] [])) #v[8, 1]
    (.letOp (n := 58) (.pure (condOp 12)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 67, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 66, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 291) (ForAllInputs (DataStorePre (π.pc code 291) (fun s => AddrMode.addr (.sib 12 (some 1) 3 .none) s ((π.pc code 291) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 291) 6 1 (.sib 12 (some 1) 3 .none)) (Reg.operands [.xmm 1, .gpr 12, .gpr 1] [])) #v[24, 12, 1]
    (.letOp (n := 56) (.out (π.pc code 292) (addR64Imm8Effect (π.pc code 292) 7 0x8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (addR64Imm8Effect (π.pc code 292) 7 0x8) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 58) (.out (π.pc code 293) (addR64Imm8Effect (π.pc code 293) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 59) (.exec (π.pc code 293) (fun s => s.RIP = (π.pc code 293)) (addR64Imm8Effect (π.pc code 293) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 65, RegMap.args [(1, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 289) (cmpR32R32Effect (π.pc code 289) 2 3 0) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 0] []) (.flag .SF)) #v[3, 0]
    (.letOp (n := 56) (.out (π.pc code 289) (cmpR32R32Effect (π.pc code 289) 2 3 0) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 0] []) (.flag .OF)) #v[3, 0]
    (.letOp (n := 57) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (cmpR32R32Effect (π.pc code 289) 2 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 58) (.pure (condOp 13)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 62, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 64, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 284) (movsdXmmM64Effect (π.pc code 284) 6 0 (.sib 5 (some 0) 3 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 5, .gpr 0] []) (.reg (.xmm 0))) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 284) (ForAllInputs (DataLoadPre (π.pc code 284) (fun s => AddrMode.addr (.sib 5 (some 0) 3 (.d8 0x0)) s ((π.pc code 284) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 284) 6 0 (.sib 5 (some 0) 3 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.letOp (n := 57) (.out (π.pc code 285) (mulsdXmmM64Effect (π.pc code 285) 4 0 (.base 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 2] []) (.reg (.mxcsr))) #v[55, 39, 2]
    (.letOp (n := 58) (.out (π.pc code 285) (mulsdXmmM64Effect (π.pc code 285) 4 0 (.base 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 2] []) (.reg (.xmm 0))) #v[55, 39, 2]
    (.letOp (n := 59) (.exec (π.pc code 285) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 285) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 285) + BitVec.ofNat 64 4)) 8))) (mulsdXmmM64Effect (π.pc code 285) 4 0 (.base 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 2] [])) #v[55, 39, 2]
    (.letOp (n := 60) (.out (π.pc code 286) (addR64Imm8Effect (π.pc code 286) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 286) (fun s => s.RIP = (π.pc code 286)) (addR64Imm8Effect (π.pc code 286) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.out (π.pc code 287) (subR64Imm8Effect (π.pc code 287) 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 63) (.exec (π.pc code 287) (fun s => s.RIP = (π.pc code 287)) (subR64Imm8Effect (π.pc code 287) 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 64) (.out (π.pc code 288) (addsdXmmXmmEffect (π.pc code 288) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 58, 57]
    (.letOp (n := 65) (.out (π.pc code 288) (addsdXmmXmmEffect (π.pc code 288) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 58, 57]
    (.letOp (n := 66) (.exec (π.pc code 288) (FpMasked (fun s => s.RIP = (π.pc code 288))) (addsdXmmXmmEffect (π.pc code 288) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 58, 57]
    (.terminate (.br ⟨.local 63, RegMap.args [(0, 60), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 58), (24, 65), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 276) (addR32R32Effect (π.pc code 276) 3 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 13] []) (.reg (.gpr 0))) #v[0, 13]
    (.letOp (n := 56) (.exec (π.pc code 276) (fun s => s.RIP = (π.pc code 276)) (addR32R32Effect (π.pc code 276) 3 0 13) (Reg.operands [.gpr 0, .gpr 13] [])) #v[0, 13]
    (.letOp (n := 57) (.out (π.pc code 277) (cdqeEffect (π.pc code 277) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 277) (fun s => s.RIP = (π.pc code 277)) (cdqeEffect (π.pc code 277) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 278) (subR64R64Effect (π.pc code 278) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 2]
    (.letOp (n := 60) (.exec (π.pc code 278) (fun s => s.RIP = (π.pc code 278)) (subR64R64Effect (π.pc code 278) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 2]
    (.letOp (n := 61) (.out (π.pc code 279) (leaR64Effect (π.pc code 279) 9 (.sib 11 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 11, .gpr 0] []) (.reg (.gpr 9))) #v[11, 59]
    (.letOp (n := 62) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (leaR64Effect (π.pc code 279) 9 (.sib 11 (some 0) 2 .none)) (Reg.operands [.gpr 11, .gpr 0] [])) #v[11, 59]
    (.letOp (n := 63) (.out (π.pc code 280) (movR64M64Effect (π.pc code 280) 0 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 280) (ForAllInputs (DataLoadPre (π.pc code 280) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 280) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 280) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 281) (addR64R64Effect (π.pc code 281) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[2, 63]
    (.letOp (n := 66) (.exec (π.pc code 281) (fun s => s.RIP = (π.pc code 281)) (addR64R64Effect (π.pc code 281) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 63]
    (.letOp (n := 67) (.out (π.pc code 282) (subR64R64Effect (π.pc code 282) 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 2] []) (.reg (.gpr 10))) #v[10, 65]
    (.letOp (n := 68) (.exec (π.pc code 282) (fun s => s.RIP = (π.pc code 282)) (subR64R64Effect (π.pc code 282) 10 2) (Reg.operands [.gpr 10, .gpr 2] [])) #v[10, 65]
    (.terminate (.br ⟨.local 65, RegMap.args [(0, 63), (1, 1), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 61), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 267) (movR64M64Effect (π.pc code 267) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 267) (ForAllInputs (DataLoadPre (π.pc code 267) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 267) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 267) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 268) (addR32R32Effect (π.pc code 268) 3 8 13) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 13] []) (.reg (.gpr 8))) #v[8, 13]
    (.letOp (n := 58) (.exec (π.pc code 268) (fun s => s.RIP = (π.pc code 268)) (addR32R32Effect (π.pc code 268) 3 8 13) (Reg.operands [.gpr 8, .gpr 13] [])) #v[8, 13]
    (.letOp (n := 59) (.out (π.pc code 269) (addR32Imm8Effect (π.pc code 269) 4 13 0x1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 269) (fun s => s.RIP = (π.pc code 269)) (addR32Imm8Effect (π.pc code 269) 4 13 0x1) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 270) (leaR64Effect (π.pc code 270) 11 (.rip (π.rel32 code 15))) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 270) (fun s => s.RIP = (π.pc code 270)) (leaR64Effect (π.pc code 270) 11 (.rip (π.rel32 code 15))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 271) (movsxdR64R32Effect (π.pc code 271) 3 1 13) (EffectPart.reads (.reg (.gpr 1)) [.gpr 13] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 271) (fun s => s.RIP = (π.pc code 271)) (movsxdR64R32Effect (π.pc code 271) 3 1 13) (Reg.operands [.gpr 13] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 272) (leaR64Effect (π.pc code 272) 10 (.sib 1 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 1, .gpr 0] []) (.reg (.gpr 10))) #v[63, 55]
    (.letOp (n := 66) (.exec (π.pc code 272) (fun s => s.RIP = (π.pc code 272)) (leaR64Effect (π.pc code 272) 10 (.sib 1 (some 0) 0 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[63, 55]
    (.letOp (n := 67) (.out (π.pc code 273) (movR64M64Effect (π.pc code 273) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 273) (ForAllInputs (DataLoadPre (π.pc code 273) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 273) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 273) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.out (π.pc code 274) (leaR64Effect (π.pc code 274) 7 (.sib 0 (some 10) 3 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 10] []) (.reg (.gpr 7))) #v[67, 65]
    (.letOp (n := 70) (.exec (π.pc code 274) (fun s => s.RIP = (π.pc code 274)) (leaR64Effect (π.pc code 274) 7 (.sib 0 (some 10) 3 .none)) (Reg.operands [.gpr 0, .gpr 10] [])) #v[67, 65]
    (.letOp (n := 71) (.out (π.pc code 275) (movR32M32LowEffect (π.pc code 275) 0 (.sib 4 none 0 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 275) (ForAllInputs (DataLoadPre (π.pc code 275) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1c)) s ((π.pc code 275) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 275) 0 (.sib 4 none 0 (.d8 0x1c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 61, RegMap.args [(0, 71), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 69), (8, 57), (10, 65), (11, 61), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 263) (movR32M32LowEffect (π.pc code 263) 1 (.base 0 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 263) (ForAllInputs (DataLoadPre (π.pc code 263) (fun s => AddrMode.addr (.base 0 (.d8 0xfc)) s ((π.pc code 263) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 263) 1 (.base 0 (.d8 0xfc))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 264) (subR64Imm8Effect (π.pc code 264) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (subR64Imm8Effect (π.pc code 264) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 265) (testR32R32Effect (π.pc code 265) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 265) (fun s => s.RIP = (π.pc code 265)) (testR32R32Effect (π.pc code 265) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 58, RegMap.args [(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 60, RegMap.args [(0, 57), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 262) (addR32Imm8Effect (π.pc code 262) 4 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (addR32Imm8Effect (π.pc code 262) 4 8 0x1) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 59, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 259) (movR64M64Effect (π.pc code 259) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 259) (ForAllInputs (DataLoadPre (π.pc code 259) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 259) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 259) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 260) (movR32Imm32Effect (π.pc code 260) 6 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (movR32Imm32Effect (π.pc code 260) 6 8 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 59, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 257) (testR32R32Effect (π.pc code 257) 2 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[7, 7]
    (.letOp (n := 56) (.exec (π.pc code 257) (fun s => s.RIP = (π.pc code 257)) (testR32R32Effect (π.pc code 257) 2 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 69, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 57, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 255) (cmpR32R32Effect (π.pc code 255) 3 14 0) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 0] []) (.flag .ZF)) #v[14, 0]
    (.letOp (n := 56) (.out (π.pc code 255) (cmpR32R32Effect (π.pc code 255) 3 14 0) (EffectPart.reads (.flag .SF) [.gpr 14, .gpr 0] []) (.flag .SF)) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 255) (cmpR32R32Effect (π.pc code 255) 3 14 0) (EffectPart.reads (.flag .OF) [.gpr 14, .gpr 0] []) (.flag .OF)) #v[14, 0]
    (.letOp (n := 58) (.exec (π.pc code 255) (fun s => s.RIP = (π.pc code 255)) (cmpR32R32Effect (π.pc code 255) 3 14 0) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 54, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 56, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 252) (orR32M32Effect (π.pc code 252) 4 7 (.sib 15 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 15, .gpr 0] []) (.reg (.gpr 7))) #v[7, 15, 0]
    (.letOp (n := 56) (.exec (π.pc code 252) (ForAllInputs (DataLoadPre (π.pc code 252) (fun s => AddrMode.addr (.sib 15 (some 0) 2 .none) s ((π.pc code 252) + BitVec.ofNat 64 4)) 4)) (orR32M32Effect (π.pc code 252) 4 7 (.sib 15 (some 0) 2 .none)) (Reg.operands [.gpr 7, .gpr 15, .gpr 0] [])) #v[7, 15, 0]
    (.letOp (n := 57) (.out (π.pc code 253) (orR32M32Effect (π.pc code 253) 5 7 (.sib 15 (some 0) 2 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 15, .gpr 0] []) (.reg (.gpr 7))) #v[55, 15, 0]
    (.letOp (n := 58) (.exec (π.pc code 253) (ForAllInputs (DataLoadPre (π.pc code 253) (fun s => AddrMode.addr (.sib 15 (some 0) 2 (.d8 0xfc)) s ((π.pc code 253) + BitVec.ofNat 64 5)) 4)) (orR32M32Effect (π.pc code 253) 5 7 (.sib 15 (some 0) 2 (.d8 0xfc))) (Reg.operands [.gpr 7, .gpr 15, .gpr 0] [])) #v[55, 15, 0]
    (.letOp (n := 59) (.out (π.pc code 254) (subR64Imm8Effect (π.pc code 254) 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 254) (fun s => s.RIP = (π.pc code 254)) (subR64Imm8Effect (π.pc code 254) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 55, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 248) (leaR32Effect (π.pc code 248) 4 0 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 248) (fun s => s.RIP = (π.pc code 248)) (leaR32Effect (π.pc code 248) 4 0 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 249) (cdqeEffect (π.pc code 249) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 249) (fun s => s.RIP = (π.pc code 249)) (cdqeEffect (π.pc code 249) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 250) (ForAllInputs (DataRmwPre (π.pc code 250) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x50)) s ((π.pc code 250) + BitVec.ofNat 64 8)) 4)) (andMImm32Effect (π.pc code 250) 8 32 (.sib 4 (some 0) 2 (.d8 0x50)) 0x3fffff) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 57]
    (.terminate (.br ⟨.local 46, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 244) (leaR32Effect (π.pc code 244) 4 0 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 244) (fun s => s.RIP = (π.pc code 244)) (leaR32Effect (π.pc code 244) 4 0 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 245) (cdqeEffect (π.pc code 245) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 245) (fun s => s.RIP = (π.pc code 245)) (cdqeEffect (π.pc code 245) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 246) (ForAllInputs (DataRmwPre (π.pc code 246) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x50)) s ((π.pc code 246) + BitVec.ofNat 64 8)) 4)) (andMImm32Effect (π.pc code 246) 8 32 (.sib 4 (some 0) 2 (.d8 0x50)) 0x7fffff) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 57]
    (.terminate (.br ⟨.local 46, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 241) (movR32M32Effect (π.pc code 241) 8 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 241) (ForAllInputs (DataLoadPre (π.pc code 241) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 241) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 241) 8 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 242) (movR64R64Effect (π.pc code 242) 10 0) (EffectPart.reads (.reg (.gpr 10)) [.gpr 0] []) (.reg (.gpr 10))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 242) (fun s => s.RIP = (π.pc code 242)) (movR64R64Effect (π.pc code 242) 10 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 237) (addR32Imm8Effect (π.pc code 237) 3 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (addR32Imm8Effect (π.pc code 237) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 238) (addR64Imm8Effect (π.pc code 238) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 238) (fun s => s.RIP = (π.pc code 238)) (addR64Imm8Effect (π.pc code 238) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 239) (cmpR32R32Effect (π.pc code 239) 3 13 7) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 7] []) (.flag .ZF)) #v[13, 55]
    (.letOp (n := 60) (.out (π.pc code 239) (cmpR32R32Effect (π.pc code 239) 3 13 7) (EffectPart.reads (.flag .SF) [.gpr 13, .gpr 7] []) (.flag .SF)) #v[13, 55]
    (.letOp (n := 61) (.out (π.pc code 239) (cmpR32R32Effect (π.pc code 239) 3 13 7) (EffectPart.reads (.flag .OF) [.gpr 13, .gpr 7] []) (.flag .OF)) #v[13, 55]
    (.letOp (n := 62) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (cmpR32R32Effect (π.pc code 239) 3 13 7) (Reg.operands [.gpr 13, .gpr 7] [])) #v[13, 55]
    (.letOp (n := 63) (.pure (condOp 14)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 43, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 51, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 229) (movsdXmmM64Effect (π.pc code 229) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 229) (ForAllInputs (DataLoadPre (π.pc code 229) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 229) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 229) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 230) (movR64M64Effect (π.pc code 230) 2 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 230) (ForAllInputs (DataLoadPre (π.pc code 230) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 230) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 230) 2 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 231) (movsdXmmM64Effect (π.pc code 231) 8 4 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.xmm 4)) [] []) (.reg (.xmm 4))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 231) (ForAllInputs (DataLoadPre (π.pc code 231) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 231) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 231) 8 4 (.rip (π.rel32 code 14))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 232) (movR32M32LowEffect (π.pc code 232) 1 (.sib 4 none 0 (.d8 0x44))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 232) (ForAllInputs (DataLoadPre (π.pc code 232) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x44)) s ((π.pc code 232) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 232) 1 (.sib 4 none 0 (.d8 0x44))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 233) (subsdXmmXmmEffect (π.pc code 233) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 64) (.out (π.pc code 233) (subsdXmmXmmEffect (π.pc code 233) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 39]
    (.letOp (n := 65) (.exec (π.pc code 233) (FpMasked (fun s => s.RIP = (π.pc code 233))) (subsdXmmXmmEffect (π.pc code 233) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 66) (.out (π.pc code 234) (movR32M32Effect (π.pc code 234) 9 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 234) (ForAllInputs (DataLoadPre (π.pc code 234) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 234) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 234) 9 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.out (π.pc code 235) (movR32M32LowEffect (π.pc code 235) 6 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 235) (ForAllInputs (DataLoadPre (π.pc code 235) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 235) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 235) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 0), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 68), (8, 8), (9, 66), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 64), (25, 25), (26, 26), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 221) (movsdXmmM64Effect (π.pc code 221) 8 0 (.rip (π.rel32 code 12))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 221) (ForAllInputs (DataLoadPre (π.pc code 221) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 221) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 221) 8 0 (.rip (π.rel32 code 12))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 222) (movR32R32Effect (π.pc code 222) 2 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 222) (fun s => s.RIP = (π.pc code 222)) (movR32R32Effect (π.pc code 222) 2 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.exec (π.pc code 223) (ForAllInputs (DataStorePre (π.pc code 223) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 223) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 223) 2 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 60) (.exec (π.pc code 224) (ForAllInputs (DataStorePre (π.pc code 224) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x44)) s ((π.pc code 224) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 224) 1 (.sib 4 none 0 (.d8 0x44))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 61) (.exec (π.pc code 225) (ForAllInputs (DataStorePre (π.pc code 225) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 225) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 225) 9 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 62) (.exec (π.pc code 226) (ForAllInputs (DataStorePre (π.pc code 226) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 226) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 226) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 63) (.exec (π.pc code 227) (ForAllInputs (DataStorePre (π.pc code 227) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 227) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 227) 6 6 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 6, .gpr 4] [])) #v[29, 4]
    (.letOp (n := 64) (.out (π.pc code 228) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 229)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 228) (ForAllInputs (DataPushPre (π.pc code 228))) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 229)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 229⟩) #v[]
    (.terminate (.call ⟨.fn "scalbn", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 64), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 49, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 216) (movsdXmmM64Effect (π.pc code 216) 8 6 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.xmm 6)) [] []) (.reg (.xmm 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 216) (ForAllInputs (DataLoadPre (π.pc code 216) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 216) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 216) 8 6 (.rip (π.rel32 code 11))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 217) (subsdXmmXmmEffect (π.pc code 217) 4 6 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 6, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 217) (subsdXmmXmmEffect (π.pc code 217) 4 6 1) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 1, .mxcsr] []) (.reg (.xmm 6))) #v[55, 24, 39]
    (.letOp (n := 59) (.exec (π.pc code 217) (FpMasked (fun s => s.RIP = (π.pc code 217))) (subsdXmmXmmEffect (π.pc code 217) 4 6 1) (Reg.operands [.xmm 6, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 218) (movapdXmmXmmEffect (π.pc code 218) 4 1 6) (EffectPart.reads (.reg (.xmm 1)) [.xmm 6] []) (.reg (.xmm 1))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 218) (fun s => s.RIP = (π.pc code 218)) (movapdXmmXmmEffect (π.pc code 218) 4 1 6) (Reg.operands [.xmm 6] [])) #v[58]
    (.letOp (n := 62) (.out (π.pc code 219) (testR32R32Effect (π.pc code 219) 3 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 63) (.exec (π.pc code 219) (fun s => s.RIP = (π.pc code 219)) (testR32R32Effect (π.pc code 219) 3 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 48, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 58), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 214) (cmpR32Imm8Effect (π.pc code 214) 3 1 0x2) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (cmpR32Imm8Effect (π.pc code 214) 3 1 0x2) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 47, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 212) (cmpR32Imm8Effect (π.pc code 212) 3 6 0x2) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (cmpR32Imm8Effect (π.pc code 212) 3 6 0x2) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 53, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 210) (cmpR32Imm8Effect (π.pc code 210) 3 6 0x1) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (cmpR32Imm8Effect (π.pc code 210) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 52, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 208) (testR32R32Effect (π.pc code 208) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 56) (.out (π.pc code 208) (testR32R32Effect (π.pc code 208) 2 6 6) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 6] []) (.flag .SF)) #v[6, 6]
    (.letOp (n := 57) (.out (π.pc code 208) (testR32R32Effect (π.pc code 208) 2 6 6) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 6] []) (.flag .OF)) #v[6, 6]
    (.letOp (n := 58) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (testR32R32Effect (π.pc code 208) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 207) (movR32Imm32Effect (π.pc code 207) 6 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (movR32Imm32Effect (π.pc code 207) 6 8 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 43, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 203) (addR32Imm8Effect (π.pc code 203) 3 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (addR32Imm8Effect (π.pc code 203) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 204) (addR64Imm8Effect (π.pc code 204) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 204) (fun s => s.RIP = (π.pc code 204)) (addR64Imm8Effect (π.pc code 204) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 205) (cmpR32R32Effect (π.pc code 205) 3 13 7) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 7] []) (.flag .ZF)) #v[13, 55]
    (.letOp (n := 60) (.out (π.pc code 205) (cmpR32R32Effect (π.pc code 205) 3 13 7) (EffectPart.reads (.flag .SF) [.gpr 13, .gpr 7] []) (.flag .SF)) #v[13, 55]
    (.letOp (n := 61) (.out (π.pc code 205) (cmpR32R32Effect (π.pc code 205) 3 13 7) (EffectPart.reads (.flag .OF) [.gpr 13, .gpr 7] []) (.flag .OF)) #v[13, 55]
    (.letOp (n := 62) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (cmpR32R32Effect (π.pc code 205) 3 13 7) (Reg.operands [.gpr 13, .gpr 7] [])) #v[13, 55]
    (.letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 40, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 42, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 200) (movR32R32Effect (π.pc code 200) 3 8 10) (EffectPart.reads (.reg (.gpr 8)) [.gpr 10] []) (.reg (.gpr 8))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (movR32R32Effect (π.pc code 200) 3 8 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 201) (subR32M32Effect (π.pc code 201) 3 8 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 0] []) (.reg (.gpr 8))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 201) (ForAllInputs (DataLoadPre (π.pc code 201) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 201) + BitVec.ofNat 64 3)) 4)) (subR32M32Effect (π.pc code 201) 3 8 (.base 0 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.exec (π.pc code 202) (ForAllInputs (DataStorePre (π.pc code 202) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 202) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 202) 8 (.base 0 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 195) (movR32Imm32Effect (π.pc code 195) 6 11 0x1000000) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (movR32Imm32Effect (π.pc code 195) 6 11 0x1000000) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 196) (subR32R32Effect (π.pc code 196) 3 11 8) (EffectPart.reads (.reg (.gpr 11)) [.gpr 11, .gpr 8] []) (.reg (.gpr 11))) #v[55, 8]
    (.letOp (n := 58) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (subR32R32Effect (π.pc code 196) 3 11 8) (Reg.operands [.gpr 11, .gpr 8] [])) #v[55, 8]
    (.letOp (n := 59) (.exec (π.pc code 197) (ForAllInputs (DataStorePre (π.pc code 197) (fun s => AddrMode.addr (.base 10 .none) s ((π.pc code 197) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 197) 11 (.base 10 .none)) (Reg.operands [.gpr 11, .gpr 10] [])) #v[57, 10]
    (.letOp (n := 60) (.out (π.pc code 198) (movR32Imm32Effect (π.pc code 198) 6 10 0xffffff) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (movR32Imm32Effect (π.pc code 198) 6 10 0xffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 60), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 193) (testR32R32Effect (π.pc code 193) 3 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (testR32R32Effect (π.pc code 193) 3 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 50, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 189) (movR32M32Effect (π.pc code 189) 8 (.base 15 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 15] []) (.reg (.gpr 8))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 189) (ForAllInputs (DataLoadPre (π.pc code 189) (fun s => AddrMode.addr (.base 15 .none) s ((π.pc code 189) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 189) 8 (.base 15 .none)) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 190) (movR64R64Effect (π.pc code 190) 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (movR64R64Effect (π.pc code 190) 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 191) (movR64R64Effect (π.pc code 191) 10 15) (EffectPart.reads (.reg (.gpr 10)) [.gpr 15] []) (.reg (.gpr 10))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (movR64R64Effect (π.pc code 191) 10 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 192) (xorR32R32Effect (π.pc code 192) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (xorR32R32Effect (π.pc code 192) 2 7 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 55), (9, 9), (10, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 185) (addR32Imm8Effect (π.pc code 185) 4 9 0x1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (addR32Imm8Effect (π.pc code 185) 4 9 0x1) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 186) (xorR32R32Effect (π.pc code 186) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (xorR32R32Effect (π.pc code 186) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 187) (testR32R32Effect (π.pc code 187) 3 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 60) (.out (π.pc code 187) (testR32R32Effect (π.pc code 187) 3 13 13) (EffectPart.reads (.flag .SF) [.gpr 13, .gpr 13] []) (.flag .SF)) #v[13, 13]
    (.letOp (n := 61) (.out (π.pc code 187) (testR32R32Effect (π.pc code 187) 3 13 13) (EffectPart.reads (.flag .OF) [.gpr 13, .gpr 13] []) (.flag .OF)) #v[13, 13]
    (.letOp (n := 62) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (testR32R32Effect (π.pc code 187) 3 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 63) (.pure (condOp 14)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 181) (movsdXmmM64Effect (π.pc code 181) 8 7 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.xmm 7)) [] []) (.reg (.xmm 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 181) (ForAllInputs (DataLoadPre (π.pc code 181) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 181) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 181) 8 7 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 182) (subsdXmmXmmEffect (π.pc code 182) 4 7 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 7, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 182) (subsdXmmXmmEffect (π.pc code 182) 4 7 1) (EffectPart.reads (.reg (.xmm 7)) [.xmm 7, .xmm 1, .mxcsr] []) (.reg (.xmm 7))) #v[55, 24, 39]
    (.letOp (n := 59) (.exec (π.pc code 182) (FpMasked (fun s => s.RIP = (π.pc code 182))) (subsdXmmXmmEffect (π.pc code 182) 4 7 1) (Reg.operands [.xmm 7, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 183) (movapdXmmXmmEffect (π.pc code 183) 4 1 7) (EffectPart.reads (.reg (.xmm 1)) [.xmm 7] []) (.reg (.xmm 1))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (movapdXmmXmmEffect (π.pc code 183) 4 1 7) (Reg.operands [.xmm 7] [])) #v[58]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 58), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 177) (addR32Imm8Effect (π.pc code 177) 4 9 0x1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (addR32Imm8Effect (π.pc code 177) 4 9 0x1) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 178) (movR32Imm32Effect (π.pc code 178) 5 1 0x2) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (movR32Imm32Effect (π.pc code 178) 5 1 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 179) (testR32R32Effect (π.pc code 179) 3 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 60) (.out (π.pc code 179) (testR32R32Effect (π.pc code 179) 3 13 13) (EffectPart.reads (.flag .SF) [.gpr 13, .gpr 13] []) (.flag .SF)) #v[13, 13]
    (.letOp (n := 61) (.out (π.pc code 179) (testR32R32Effect (π.pc code 179) 3 13 13) (EffectPart.reads (.flag .OF) [.gpr 13, .gpr 13] []) (.flag .OF)) #v[13, 13]
    (.letOp (n := 62) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (testR32R32Effect (π.pc code 179) 3 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 37, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 35, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 174) (xorR32R32Effect (π.pc code 174) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (xorR32R32Effect (π.pc code 174) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 175) (comisdXmmM64Effect (π.pc code 175) 8 1 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 58) (.out (π.pc code 175) (comisdXmmM64Effect (π.pc code 175) 8 1 (.rip (π.rel32 code 9))) (EffectPart.reads (.flag .CF) [.xmm 1, .mxcsr] []) (.flag .CF)) #v[24, 39]
    (.letOp (n := 59) (.exec (π.pc code 175) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 175) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 175) + BitVec.ofNat 64 8)) 8))) (comisdXmmM64Effect (π.pc code 175) 8 1 (.rip (π.rel32 code 9))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.letOp (n := 60) (.pure (condOp 2)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 23, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 34, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 170) (movsdXmmM64Effect (π.pc code 170) 8 5 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.xmm 5)) [] []) (.reg (.xmm 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 170) (ForAllInputs (DataLoadPre (π.pc code 170) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 170) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 170) 8 5 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 171) (subsdXmmXmmEffect (π.pc code 171) 4 5 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 5, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 171) (subsdXmmXmmEffect (π.pc code 171) 4 5 1) (EffectPart.reads (.reg (.xmm 5)) [.xmm 5, .xmm 1, .mxcsr] []) (.reg (.xmm 5))) #v[55, 24, 39]
    (.letOp (n := 59) (.exec (π.pc code 171) (FpMasked (fun s => s.RIP = (π.pc code 171))) (subsdXmmXmmEffect (π.pc code 171) 4 5 1) (Reg.operands [.xmm 5, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 172) (movapdXmmXmmEffect (π.pc code 172) 4 1 5) (EffectPart.reads (.reg (.xmm 1)) [.xmm 5] []) (.reg (.xmm 1))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 172) (fun s => s.RIP = (π.pc code 172)) (movapdXmmXmmEffect (π.pc code 172) 4 1 5) (Reg.operands [.xmm 5] [])) #v[58]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 60), (25, 25), (26, 26), (27, 27), (28, 58), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 168) (cmpR32Imm8Effect (π.pc code 168) 3 1 0x2) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (cmpR32Imm8Effect (π.pc code 168) 3 1 0x2) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 165) (addR32Imm8Effect (π.pc code 165) 4 9 0x1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (addR32Imm8Effect (π.pc code 165) 4 9 0x1) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 166) (testR32R32Effect (π.pc code 166) 3 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 58) (.out (π.pc code 166) (testR32R32Effect (π.pc code 166) 3 13 13) (EffectPart.reads (.flag .SF) [.gpr 13, .gpr 13] []) (.flag .SF)) #v[13, 13]
    (.letOp (n := 59) (.out (π.pc code 166) (testR32R32Effect (π.pc code 166) 3 13 13) (EffectPart.reads (.flag .OF) [.gpr 13, .gpr 13] []) (.flag .OF)) #v[13, 13]
    (.letOp (n := 60) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (testR32R32Effect (π.pc code 166) 3 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 159) (leaR32Effect (π.pc code 159) 4 0 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (leaR32Effect (π.pc code 159) 4 0 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 160) (cdqeEffect (π.pc code 160) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (cdqeEffect (π.pc code 160) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 161) (movR32M32LowEffect (π.pc code 161) 1 (.sib 4 (some 0) 2 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4, .gpr 0] []) (.reg (.gpr 1))) #v[4, 57]
    (.letOp (n := 60) (.exec (π.pc code 161) (ForAllInputs (DataLoadPre (π.pc code 161) (fun s => AddrMode.addr (.sib 4 (some 0) 2 (.d8 0x50)) s ((π.pc code 161) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 161) 1 (.sib 4 (some 0) 2 (.d8 0x50))) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 57]
    (.letOp (n := 61) (.out (π.pc code 162) (sarR32Effect (π.pc code 162) 3 1 23) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 162) (fun s => s.RIP = (π.pc code 162)) (sarR32Effect (π.pc code 162) 3 1 23) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 163) (testR32R32Effect (π.pc code 163) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[61, 61]
    (.letOp (n := 64) (.out (π.pc code 163) (testR32R32Effect (π.pc code 163) 2 1 1) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 1] []) (.flag .SF)) #v[61, 61]
    (.letOp (n := 65) (.out (π.pc code 163) (testR32R32Effect (π.pc code 163) 2 1 1) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 1] []) (.flag .OF)) #v[61, 61]
    (.letOp (n := 66) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (testR32R32Effect (π.pc code 163) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[61, 61]
    (.letOp (n := 67) (.pure (condOp 14)) #v[63, 64, 65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 23, RegMap.args [(0, 57), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 30, RegMap.args [(0, 57), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b28 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 33, RegMap.args (entryMap (live 28)) 56⟩ ⟨.local 29, RegMap.args (entryMap (live 28)) 56⟩))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 155) (movR32M32Effect (π.pc code 155) 7 (.sib 15 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15, .gpr 0] []) (.reg (.gpr 7))) #v[15, 0]
    (.letOp (n := 56) (.exec (π.pc code 155) (ForAllInputs (DataLoadPre (π.pc code 155) (fun s => AddrMode.addr (.sib 15 (some 0) 2 .none) s ((π.pc code 155) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 155) 7 (.sib 15 (some 0) 2 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 0]
    (.letOp (n := 57) (.out (π.pc code 156) (subR64Imm8Effect (π.pc code 156) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (subR64Imm8Effect (π.pc code 156) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 55, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 153) (cmpR32R32Effect (π.pc code 153) 3 14 0) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 0] []) (.flag .ZF)) #v[14, 0]
    (.letOp (n := 56) (.out (π.pc code 153) (cmpR32R32Effect (π.pc code 153) 3 14 0) (EffectPart.reads (.flag .SF) [.gpr 14, .gpr 0] []) (.flag .SF)) #v[14, 0]
    (.letOp (n := 57) (.out (π.pc code 153) (cmpR32R32Effect (π.pc code 153) 3 14 0) (EffectPart.reads (.flag .OF) [.gpr 14, .gpr 0] []) (.flag .OF)) #v[14, 0]
    (.letOp (n := 58) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (cmpR32R32Effect (π.pc code 153) 3 14 0) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 57, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 146) (leaR32Effect (π.pc code 146) 4 8 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 13] []) (.reg (.gpr 8))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (leaR32Effect (π.pc code 146) 4 8 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 147) (xorR32R32Effect (π.pc code 147) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (xorR32R32Effect (π.pc code 147) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 148) (movR32R32Effect (π.pc code 148) 3 10 8) (EffectPart.reads (.reg (.gpr 10)) [.gpr 8] []) (.reg (.gpr 10))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (movR32R32Effect (π.pc code 148) 3 10 8) (Reg.operands [.gpr 8] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 149) (movsxdR64R32Effect (π.pc code 149) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (movsxdR64R32Effect (π.pc code 149) 3 0 8) (Reg.operands [.gpr 8] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 150) (subR32R32Effect (π.pc code 150) 3 10 14) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 14] []) (.reg (.gpr 10))) #v[59, 14]
    (.letOp (n := 64) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (subR32R32Effect (π.pc code 150) 3 10 14) (Reg.operands [.gpr 10, .gpr 14] [])) #v[59, 14]
    (.letOp (n := 65) (.out (π.pc code 151) (andR32Imm8Effect (π.pc code 151) 4 10 0x1) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (andR32Imm8Effect (π.pc code 151) 4 10 0x1) (Reg.operands [.gpr 10] [])) #v[63]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 55, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 26, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b24 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 74, RegMap.args (entryMap (live 24)) 56⟩ ⟨.local 25, RegMap.args (entryMap (live 24)) 56⟩))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 142) (pxorXmmXmmEffect (π.pc code 142) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (pxorXmmXmmEffect (π.pc code 142) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 143) (ucomisdXmmXmmEffect (π.pc code 143) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 55, 39]
    (.letOp (n := 58) (.out (π.pc code 143) (ucomisdXmmXmmEffect (π.pc code 143) 4 1 0) (EffectPart.reads (.flag .PF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .PF)) #v[24, 55, 39]
    (.letOp (n := 59) (.out (π.pc code 143) (ucomisdXmmXmmEffect (π.pc code 143) 4 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[24, 55, 39]
    (.letOp (n := 60) (.exec (π.pc code 143) (FpMasked (fun s => s.RIP = (π.pc code 143))) (ucomisdXmmXmmEffect (π.pc code 143) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 55, 39]
    (.letOp (n := 61) (.pure (condOp 10)) #v[58]
    (.terminate (.condBr (Fin.last 61) ⟨.local 74, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (17, 58), (19, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (17, 58), (19, 59), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 134) (movR32Imm32Effect (π.pc code 134) 5 1 0x17) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (movR32Imm32Effect (π.pc code 134) 5 1 0x17) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 135) (subR32R32Effect (π.pc code 135) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[0, 8]
    (.letOp (n := 58) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (subR32R32Effect (π.pc code 135) 3 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[0, 8]
    (.letOp (n := 59) (.out (π.pc code 136) (subR32R32Effect (π.pc code 136) 2 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 6] []) (.reg (.gpr 1))) #v[55, 6]
    (.letOp (n := 60) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (subR32R32Effect (π.pc code 136) 2 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 61) (.exec (π.pc code 137) (ForAllInputs (DataStorePre (π.pc code 137) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x50)) s ((π.pc code 137) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 137) 0 (.sib 4 (some 7) 2 (.d8 0x50))) (Reg.operands [.gpr 0, .gpr 4, .gpr 7] [])) #v[57, 4, 7]
    (.letOp (n := 62) (.out (π.pc code 138) (sarR32ClEffect (π.pc code 138) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57, 59]
    (.letOp (n := 63) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (sarR32ClEffect (π.pc code 138) 2 0) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57, 59]
    (.letOp (n := 64) (.out (π.pc code 139) (movR32R32Effect (π.pc code 139) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (movR32R32Effect (π.pc code 139) 2 1 0) (Reg.operands [.gpr 0] [])) #v[62]
    (.letOp (n := 66) (.out (π.pc code 140) (testR32R32Effect (π.pc code 140) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[62, 62]
    (.letOp (n := 67) (.out (π.pc code 140) (testR32R32Effect (π.pc code 140) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[62, 62]
    (.letOp (n := 68) (.out (π.pc code 140) (testR32R32Effect (π.pc code 140) 2 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[62, 62]
    (.letOp (n := 69) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (testR32R32Effect (π.pc code 140) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[62, 62]
    (.letOp (n := 70) (.pure (condOp 15)) #v[66, 67, 68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 36, RegMap.args [(0, 62), (1, 64), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (20, 67), (21, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 23, RegMap.args [(0, 62), (1, 64), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (20, 67), (21, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 125) (leaR32Effect (π.pc code 125) 4 7 (.base 13 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (leaR32Effect (π.pc code 125) 4 7 (.base 13 (.d8 0xff))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 126) (movR32Imm32Effect (π.pc code 126) 5 1 0x18) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movR32Imm32Effect (π.pc code 126) 5 1 0x18) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 127) (movsxdR64R32Effect (π.pc code 127) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (movsxdR64R32Effect (π.pc code 127) 3 7 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 128) (subR32R32Effect (π.pc code 128) 2 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 6] []) (.reg (.gpr 1))) #v[57, 6]
    (.letOp (n := 62) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (subR32R32Effect (π.pc code 128) 2 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[57, 6]
    (.letOp (n := 63) (.out (π.pc code 129) (movR32M32LowEffect (π.pc code 129) 0 (.sib 4 (some 7) 2 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 7] []) (.reg (.gpr 0))) #v[4, 59]
    (.letOp (n := 64) (.exec (π.pc code 129) (ForAllInputs (DataLoadPre (π.pc code 129) (fun s => AddrMode.addr (.sib 4 (some 7) 2 (.d8 0x50)) s ((π.pc code 129) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 129) 0 (.sib 4 (some 7) 2 (.d8 0x50))) (Reg.operands [.gpr 4, .gpr 7] [])) #v[4, 59]
    (.letOp (n := 65) (.out (π.pc code 130) (movR32R32Effect (π.pc code 130) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (movR32R32Effect (π.pc code 130) 3 8 0) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 131) (sarR32ClEffect (π.pc code 131) 3 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[65, 61]
    (.letOp (n := 68) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (sarR32ClEffect (π.pc code 131) 3 8) (Reg.operands [.gpr 8, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65, 61]
    (.letOp (n := 69) (.out (π.pc code 132) (addR32R32Effect (π.pc code 132) 3 9 8) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 8] []) (.reg (.gpr 9))) #v[9, 67]
    (.letOp (n := 70) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (addR32R32Effect (π.pc code 132) 3 9 8) (Reg.operands [.gpr 9, .gpr 8] [])) #v[9, 67]
    (.letOp (n := 71) (.out (π.pc code 133) (shlR32ClEffect (π.pc code 133) 3 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[67, 61]
    (.letOp (n := 72) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (shlR32ClEffect (π.pc code 133) 3 8) (Reg.operands [.gpr 8, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[67, 61]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 71), (9, 69), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 113) (movsdXmmM64Effect (π.pc code 113) 5 1 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 113) (ForAllInputs (DataLoadPre (π.pc code 113) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 113) + BitVec.ofNat 64 5)) 8)) (movsdXmmM64Effect (π.pc code 113) 5 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 114) (movR32M32LowEffect (π.pc code 114) 6 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 114) (ForAllInputs (DataLoadPre (π.pc code 114) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 114) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 114) 6 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 115) (mulsdXmmM64Effect (π.pc code 115) 8 0 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 60) (.out (π.pc code 115) (mulsdXmmM64Effect (π.pc code 115) 8 0 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 39]
    (.letOp (n := 61) (.exec (π.pc code 115) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 115) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 115) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 115) 8 0 (.rip (π.rel32 code 6))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.letOp (n := 62) (.out (π.pc code 116) (movR64M64Effect (π.pc code 116) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 116) (ForAllInputs (DataLoadPre (π.pc code 116) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 116) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 116) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 117) (testR32R32Effect (π.pc code 117) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 65) (.out (π.pc code 117) (testR32R32Effect (π.pc code 117) 2 6 6) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 6] []) (.flag .SF)) #v[57, 57]
    (.letOp (n := 66) (.out (π.pc code 117) (testR32R32Effect (π.pc code 117) 2 6 6) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 6] []) (.flag .OF)) #v[57, 57]
    (.letOp (n := 67) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (testR32R32Effect (π.pc code 117) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[57, 57]
    (.letOp (n := 68) (.out (π.pc code 118) (movsdXmmM64Effect (π.pc code 118) 8 4 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.xmm 4)) [] []) (.reg (.xmm 4))) #v[]
    (.letOp (n := 69) (.exec (π.pc code 118) (ForAllInputs (DataLoadPre (π.pc code 118) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 118) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 118) 8 4 (.rip (π.rel32 code 7))) (Reg.operands [] [])) #v[]
    (.letOp (n := 70) (.out (π.pc code 119) (subsdXmmXmmEffect (π.pc code 119) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 60, 59]
    (.letOp (n := 71) (.out (π.pc code 119) (subsdXmmXmmEffect (π.pc code 119) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 60, 59]
    (.letOp (n := 72) (.exec (π.pc code 119) (FpMasked (fun s => s.RIP = (π.pc code 119))) (subsdXmmXmmEffect (π.pc code 119) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 60, 59]
    (.letOp (n := 73) (.out (π.pc code 120) (pxorXmmXmmEffect (π.pc code 120) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[60, 60]
    (.letOp (n := 74) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (pxorXmmXmmEffect (π.pc code 120) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[60, 60]
    (.letOp (n := 75) (.out (π.pc code 121) (cvttsd2siR32XmmEffect (π.pc code 121) 5 9 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[71, 70]
    (.letOp (n := 76) (.out (π.pc code 121) (cvttsd2siR32XmmEffect (π.pc code 121) 5 9 1) (EffectPart.reads (.reg (.gpr 9)) [.xmm 1, .mxcsr] []) (.reg (.gpr 9))) #v[71, 70]
    (.letOp (n := 77) (.exec (π.pc code 121) (FpMasked (fun s => s.RIP = (π.pc code 121))) (cvttsd2siR32XmmEffect (π.pc code 121) 5 9 1) (Reg.operands [.xmm 1, .mxcsr] [])) #v[71, 70]
    (.letOp (n := 78) (.out (π.pc code 122) (cvtsi2sdXmmR32Effect (π.pc code 122) 5 0 9) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .gpr 9, .mxcsr] []) (.reg (.mxcsr))) #v[73, 76, 75]
    (.letOp (n := 79) (.out (π.pc code 122) (cvtsi2sdXmmR32Effect (π.pc code 122) 5 0 9) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .gpr 9, .mxcsr] []) (.reg (.xmm 0))) #v[73, 76, 75]
    (.letOp (n := 80) (.exec (π.pc code 122) (FpMasked (fun s => s.RIP = (π.pc code 122))) (cvtsi2sdXmmR32Effect (π.pc code 122) 5 0 9) (Reg.operands [.xmm 0, .gpr 9, .mxcsr] [])) #v[73, 76, 75]
    (.letOp (n := 81) (.out (π.pc code 123) (subsdXmmXmmEffect (π.pc code 123) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[71, 79, 78]
    (.letOp (n := 82) (.out (π.pc code 123) (subsdXmmXmmEffect (π.pc code 123) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[71, 79, 78]
    (.letOp (n := 83) (.exec (π.pc code 123) (FpMasked (fun s => s.RIP = (π.pc code 123))) (subsdXmmXmmEffect (π.pc code 123) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[71, 79, 78]
    (.letOp (n := 84) (.pure (condOp 14)) #v[64, 65, 66]
    (.terminate (.condBr (Fin.last 84) ⟨.local 28, RegMap.args [(0, 0), (2, 62), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 76), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 79), (24, 82), (25, 25), (26, 26), (27, 68), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩ ⟨.local 21, RegMap.args [(0, 0), (2, 62), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 76), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 79), (24, 82), (25, 25), (26, 26), (27, 68), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (movapdXmmXmmEffect (π.pc code 108) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (movapdXmmXmmEffect (π.pc code 108) 4 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 109) (movsdXmmM64Effect (π.pc code 109) 8 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 109) (ForAllInputs (DataLoadPre (π.pc code 109) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 109) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 109) 8 0 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 110) (ForAllInputs (DataStorePre (π.pc code 110) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 110) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 110) 5 1 (.sib 4 none 0 .none)) (Reg.operands [.xmm 1, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 60) (.out (π.pc code 111) (mulsdXmmXmmEffect (π.pc code 111) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[57, 55, 39]
    (.letOp (n := 61) (.out (π.pc code 111) (mulsdXmmXmmEffect (π.pc code 111) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[57, 55, 39]
    (.letOp (n := 62) (.exec (π.pc code 111) (FpMasked (fun s => s.RIP = (π.pc code 111))) (mulsdXmmXmmEffect (π.pc code 111) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[57, 55, 39]
    (.letOp (n := 63) (.out (π.pc code 112) (callEffect (fun _ => (π.sym "floor")) (π.pc code 113)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 112) (ForAllInputs (DataPushPre (π.pc code 112))) (callEffect (fun _ => (π.sym "floor")) (π.pc code 113)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 113⟩) #v[]
    (.terminate (.call ⟨.fn "floor", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 20, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 104) (movR32R32Effect (π.pc code 104) 2 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (movR32R32Effect (π.pc code 104) 2 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 105) (ForAllInputs (DataStorePre (π.pc code 105) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 105) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 105) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 58) (.exec (π.pc code 106) (ForAllInputs (DataStorePre (π.pc code 106) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 106) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 106) 6 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 59) (.out (π.pc code 107) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 108)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 107) (ForAllInputs (DataPushPre (π.pc code 107))) (callEffect (fun _ => (π.sym "scalbn")) (π.pc code 108)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 108⟩) #v[]
    (.terminate (.call ⟨.fn "scalbn", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 101) (subR64Imm8Effect (π.pc code 101) 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (subR64Imm8Effect (π.pc code 101) 0 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 102) (testR32R32Effect (π.pc code 102) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 58) (.out (π.pc code 102) (testR32R32Effect (π.pc code 102) 2 1 1) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 1] []) (.flag .SF)) #v[1, 1]
    (.letOp (n := 59) (.out (π.pc code 102) (testR32R32Effect (π.pc code 102) 2 1 1) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 1] []) (.flag .OF)) #v[1, 1]
    (.letOp (n := 60) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (testR32R32Effect (π.pc code 102) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 16, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 18, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 87) (movapdXmmXmmEffect (π.pc code 87) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (movapdXmmXmmEffect (π.pc code 87) 4 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 88) (subR32Imm8Effect (π.pc code 88) 3 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (subR32Imm8Effect (π.pc code 88) 3 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 89) (addR64Imm8Effect (π.pc code 89) 7 0x4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (addR64Imm8Effect (π.pc code 89) 7 0x4) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 90) (mulsdXmmXmmEffect (π.pc code 90) 4 1 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[55, 27, 39]
    (.letOp (n := 62) (.out (π.pc code 90) (mulsdXmmXmmEffect (π.pc code 90) 4 1 4) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.xmm 1))) #v[55, 27, 39]
    (.letOp (n := 63) (.exec (π.pc code 90) (FpMasked (fun s => s.RIP = (π.pc code 90))) (mulsdXmmXmmEffect (π.pc code 90) 4 1 4) (Reg.operands [.xmm 1, .xmm 4, .mxcsr] [])) #v[55, 27, 39]
    (.letOp (n := 64) (.out (π.pc code 91) (cvttsd2siR32XmmEffect (π.pc code 91) 5 8 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[62, 61]
    (.letOp (n := 65) (.out (π.pc code 91) (cvttsd2siR32XmmEffect (π.pc code 91) 5 8 1) (EffectPart.reads (.reg (.gpr 8)) [.xmm 1, .mxcsr] []) (.reg (.gpr 8))) #v[62, 61]
    (.letOp (n := 66) (.exec (π.pc code 91) (FpMasked (fun s => s.RIP = (π.pc code 91))) (cvttsd2siR32XmmEffect (π.pc code 91) 5 8 1) (Reg.operands [.xmm 1, .mxcsr] [])) #v[62, 61]
    (.letOp (n := 67) (.out (π.pc code 92) (pxorXmmXmmEffect (π.pc code 92) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[62, 62]
    (.letOp (n := 68) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (pxorXmmXmmEffect (π.pc code 92) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[62, 62]
    (.letOp (n := 69) (.out (π.pc code 93) (cvtsi2sdXmmR32Effect (π.pc code 93) 5 1 8) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .gpr 8, .mxcsr] []) (.reg (.mxcsr))) #v[67, 65, 64]
    (.letOp (n := 70) (.out (π.pc code 93) (cvtsi2sdXmmR32Effect (π.pc code 93) 5 1 8) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .gpr 8, .mxcsr] []) (.reg (.xmm 1))) #v[67, 65, 64]
    (.letOp (n := 71) (.exec (π.pc code 93) (FpMasked (fun s => s.RIP = (π.pc code 93))) (cvtsi2sdXmmR32Effect (π.pc code 93) 5 1 8) (Reg.operands [.xmm 1, .gpr 8, .mxcsr] [])) #v[67, 65, 64]
    (.letOp (n := 72) (.out (π.pc code 94) (movapdXmmXmmEffect (π.pc code 94) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 1] []) (.reg (.xmm 2))) #v[70]
    (.letOp (n := 73) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movapdXmmXmmEffect (π.pc code 94) 4 2 1) (Reg.operands [.xmm 1] [])) #v[70]
    (.letOp (n := 74) (.out (π.pc code 95) (addsdXmmM64Effect (π.pc code 95) 4 1 (.base 0 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr, .gpr 0] []) (.reg (.mxcsr))) #v[70, 69, 0]
    (.letOp (n := 75) (.out (π.pc code 95) (addsdXmmM64Effect (π.pc code 95) 4 1 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr, .gpr 0] []) (.reg (.xmm 1))) #v[70, 69, 0]
    (.letOp (n := 76) (.exec (π.pc code 95) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 95) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 95) + BitVec.ofNat 64 4)) 8))) (addsdXmmM64Effect (π.pc code 95) 4 1 (.base 0 .none)) (Reg.operands [.xmm 1, .mxcsr, .gpr 0] [])) #v[70, 69, 0]
    (.letOp (n := 77) (.out (π.pc code 96) (mulsdXmmXmmEffect (π.pc code 96) 4 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[72, 26, 74]
    (.letOp (n := 78) (.out (π.pc code 96) (mulsdXmmXmmEffect (π.pc code 96) 4 2 3) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.xmm 2))) #v[72, 26, 74]
    (.letOp (n := 79) (.exec (π.pc code 96) (FpMasked (fun s => s.RIP = (π.pc code 96))) (mulsdXmmXmmEffect (π.pc code 96) 4 2 3) (Reg.operands [.xmm 2, .xmm 3, .mxcsr] [])) #v[72, 26, 74]
    (.letOp (n := 80) (.out (π.pc code 97) (subsdXmmXmmEffect (π.pc code 97) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[23, 78, 77]
    (.letOp (n := 81) (.out (π.pc code 97) (subsdXmmXmmEffect (π.pc code 97) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[23, 78, 77]
    (.letOp (n := 82) (.exec (π.pc code 97) (FpMasked (fun s => s.RIP = (π.pc code 97))) (subsdXmmXmmEffect (π.pc code 97) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[23, 78, 77]
    (.letOp (n := 83) (.out (π.pc code 98) (cvttsd2siR32XmmEffect (π.pc code 98) 5 8 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[81, 80]
    (.letOp (n := 84) (.out (π.pc code 98) (cvttsd2siR32XmmEffect (π.pc code 98) 5 8 0) (EffectPart.reads (.reg (.gpr 8)) [.xmm 0, .mxcsr] []) (.reg (.gpr 8))) #v[81, 80]
    (.letOp (n := 85) (.exec (π.pc code 98) (FpMasked (fun s => s.RIP = (π.pc code 98))) (cvttsd2siR32XmmEffect (π.pc code 98) 5 8 0) (Reg.operands [.xmm 0, .mxcsr] [])) #v[81, 80]
    (.letOp (n := 86) (.out (π.pc code 99) (movapdXmmXmmEffect (π.pc code 99) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[75]
    (.letOp (n := 87) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (movapdXmmXmmEffect (π.pc code 99) 4 0 1) (Reg.operands [.xmm 1] [])) #v[75]
    (.letOp (n := 88) (.exec (π.pc code 100) (ForAllInputs (DataStorePre (π.pc code 100) (fun s => AddrMode.addr (.base 7 (.d8 0xfc)) s ((π.pc code 100) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 100) 8 (.base 7 (.d8 0xfc))) (Reg.operands [.gpr 8, .gpr 7] [])) #v[84, 59]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 84), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 86), (24, 75), (25, 78), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 89⟩)))))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 80) (leaR64Effect (π.pc code 80) 15 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (leaR64Effect (π.pc code 80) 15 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 81) (movsxdR64R32Effect (π.pc code 81) 3 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movsxdR64R32Effect (π.pc code 81) 3 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 82) (movsdXmmM64Effect (π.pc code 82) 8 4 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 4)) [] []) (.reg (.xmm 4))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 82) (ForAllInputs (DataLoadPre (π.pc code 82) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 82) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 82) 8 4 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 83) (movR32R32Effect (π.pc code 83) 3 13 14) (EffectPart.reads (.reg (.gpr 13)) [.gpr 14] []) (.reg (.gpr 13))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR32R32Effect (π.pc code 83) 3 13 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.out (π.pc code 84) (leaR64Effect (π.pc code 84) 0 (.sib 15 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15, .gpr 0] []) (.reg (.gpr 0))) #v[55, 57]
    (.letOp (n := 64) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (leaR64Effect (π.pc code 84) 0 (.sib 15 (some 0) 2 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[55, 57]
    (.letOp (n := 65) (.exec (π.pc code 85) (ForAllInputs (DataStorePre (π.pc code 85) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 85) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 85) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[63, 4]
    (.terminate (.br ⟨.local 68, RegMap.args [(0, 63), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (12, 12), (13, 61), (14, 14), (15, 55), (22, 22), (24, 24), (25, 25), (27, 59), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (movR64R64Effect (π.pc code 76) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movR64R64Effect (π.pc code 76) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 77) (xorR32R32Effect (π.pc code 77) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (xorR32R32Effect (π.pc code 77) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 78) (pxorXmmXmmEffect (π.pc code 78) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 60) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (pxorXmmXmmEffect (π.pc code 78) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (24, 59), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (cmpR32R32Effect (π.pc code 74) 3 14 1) (EffectPart.reads (.flag .SF) [.gpr 14, .gpr 1] []) (.flag .SF)) #v[14, 1]
    (.letOp (n := 56) (.out (π.pc code 74) (cmpR32R32Effect (π.pc code 74) 3 14 1) (EffectPart.reads (.flag .OF) [.gpr 14, .gpr 1] []) (.flag .OF)) #v[14, 1]
    (.letOp (n := 57) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (cmpR32R32Effect (π.pc code 74) 3 14 1) (Reg.operands [.gpr 14, .gpr 1] [])) #v[14, 1]
    (.letOp (n := 58) (.pure (condOp 12)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 15, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (20, 55), (21, 56), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 14, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (20, 55), (21, 56), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.sib 12 (some 1) 3 .none) s ((π.pc code 71) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 71) 6 1 (.sib 12 (some 1) 3 .none)) (Reg.operands [.xmm 1, .gpr 12, .gpr 1] [])) #v[24, 12, 1]
    (.letOp (n := 56) (.out (π.pc code 72) (addR64Imm8Effect (π.pc code 72) 7 0x8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (addR64Imm8Effect (π.pc code 72) 7 0x8) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 58) (.out (π.pc code 73) (addR64Imm8Effect (π.pc code 73) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 59) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (addR64Imm8Effect (π.pc code 73) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 13, RegMap.args [(1, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (cmpR32R32Effect (π.pc code 69) 2 3 0) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 0] []) (.flag .SF)) #v[3, 0]
    (.letOp (n := 56) (.out (π.pc code 69) (cmpR32R32Effect (π.pc code 69) 2 3 0) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 0] []) (.flag .OF)) #v[3, 0]
    (.letOp (n := 57) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (cmpR32R32Effect (π.pc code 69) 2 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 58) (.pure (condOp 13)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (20, 55), (21, 56), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (20, 55), (21, 56), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (movsdXmmM64Effect (π.pc code 64) 6 0 (.sib 5 (some 0) 3 (.d8 0x0))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 5, .gpr 0] []) (.reg (.xmm 0))) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 64) (ForAllInputs (DataLoadPre (π.pc code 64) (fun s => AddrMode.addr (.sib 5 (some 0) 3 (.d8 0x0)) s ((π.pc code 64) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 64) 6 0 (.sib 5 (some 0) 3 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.letOp (n := 57) (.out (π.pc code 65) (mulsdXmmM64Effect (π.pc code 65) 4 0 (.base 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 2] []) (.reg (.mxcsr))) #v[55, 39, 2]
    (.letOp (n := 58) (.out (π.pc code 65) (mulsdXmmM64Effect (π.pc code 65) 4 0 (.base 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 2] []) (.reg (.xmm 0))) #v[55, 39, 2]
    (.letOp (n := 59) (.exec (π.pc code 65) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 65) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 65) + BitVec.ofNat 64 4)) 8))) (mulsdXmmM64Effect (π.pc code 65) 4 0 (.base 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 2] [])) #v[55, 39, 2]
    (.letOp (n := 60) (.out (π.pc code 66) (addR64Imm8Effect (π.pc code 66) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (addR64Imm8Effect (π.pc code 66) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.out (π.pc code 67) (subR64Imm8Effect (π.pc code 67) 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 63) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (subR64Imm8Effect (π.pc code 67) 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 64) (.out (π.pc code 68) (addsdXmmXmmEffect (π.pc code 68) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 58, 57]
    (.letOp (n := 65) (.out (π.pc code 68) (addsdXmmXmmEffect (π.pc code 68) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 58, 57]
    (.letOp (n := 66) (.exec (π.pc code 68) (FpMasked (fun s => s.RIP = (π.pc code 68))) (addsdXmmXmmEffect (π.pc code 68) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 58, 57]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 60), (1, 1), (2, 62), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (14, 14), (22, 22), (23, 58), (24, 65), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movR64M64Effect (π.pc code 55) 1 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 55) (ForAllInputs (DataLoadPre (π.pc code 55) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 55) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 55) 1 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 56) (movsxdR64R32Effect (π.pc code 56) 3 0 9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 9] []) (.reg (.gpr 0))) #v[9]
    (.letOp (n := 58) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movsxdR64R32Effect (π.pc code 56) 3 0 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 59) (.out (π.pc code 57) (leaR64Effect (π.pc code 57) 12 (.sib 4 none 0 (.d32 0x1e0))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (leaR64Effect (π.pc code 57) 12 (.sib 4 none 0 (.d32 0x1e0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 58) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 58) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 62) (.out (π.pc code 59) (subR64Imm8Effect (π.pc code 59) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (subR64Imm8Effect (π.pc code 59) 0 0x1) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 64) (.out (π.pc code 60) (leaR64Effect (π.pc code 60) 7 (.sib 1 (some 0) 3 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1, .gpr 0] []) (.reg (.gpr 7))) #v[55, 62]
    (.letOp (n := 65) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (leaR64Effect (π.pc code 60) 7 (.sib 1 (some 0) 3 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 62]
    (.letOp (n := 66) (.exec (π.pc code 61) (ForAllInputs (DataStorePre (π.pc code 61) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 61) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 61) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[62, 4]
    (.letOp (n := 67) (.out (π.pc code 62) (xorR32R32Effect (π.pc code 62) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (xorR32R32Effect (π.pc code 62) 2 1 1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 62), (1, 67), (3, 3), (4, 4), (5, 5), (6, 6), (7, 64), (8, 8), (9, 9), (11, 11), (12, 59), (14, 14), (22, 22), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (pxorXmmXmmEffect (π.pc code 52) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (pxorXmmXmmEffect (π.pc code 52) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 53) (cvtsi2sdXmmM32Effect (π.pc code 53) 6 0 (.sib 8 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 8, .gpr 0] []) (.reg (.mxcsr))) #v[55, 39, 8, 0]
    (.letOp (n := 58) (.out (π.pc code 53) (cvtsi2sdXmmM32Effect (π.pc code 53) 6 0 (.sib 8 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 8, .gpr 0] []) (.reg (.xmm 0))) #v[55, 39, 8, 0]
    (.letOp (n := 59) (.exec (π.pc code 53) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.sib 8 (some 0) 2 .none) s ((π.pc code 53) + BitVec.ofNat 64 6)) 4))) (cvtsi2sdXmmM32Effect (π.pc code 53) 6 0 (.sib 8 (some 0) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 8, .gpr 0] [])) #v[55, 39, 8, 0]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (22, 22), (23, 58), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movR32R32Effect (π.pc code 48) 2 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR32R32Effect (π.pc code 48) 2 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 49) (pxorXmmXmmEffect (π.pc code 49) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (pxorXmmXmmEffect (π.pc code 49) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 59) (.out (π.pc code 50) (addR32R32Effect (π.pc code 50) 2 7 0) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 0] []) (.flag .SF)) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (addR32R32Effect (π.pc code 50) 2 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.pure (condOp 8)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (20, 59), (22, 22), (23, 57), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (20, 59), (22, 22), (23, 57), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (cmpR32R32Effect (π.pc code 46) 2 2 0) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 0] []) (.flag .SF)) #v[2, 0]
    (.letOp (n := 56) (.out (π.pc code 46) (cmpR32R32Effect (π.pc code 46) 2 2 0) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 0] []) (.flag .OF)) #v[2, 0]
    (.letOp (n := 57) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (cmpR32R32Effect (π.pc code 46) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 0]
    (.letOp (n := 58) (.pure (condOp 12)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (11, 11), (14, 14), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (movR64M64Effect (π.pc code 43) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 43) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 43) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.sib 7 (some 0) 3 .none) s ((π.pc code 44) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 44) 5 0 (.sib 7 (some 0) 3 .none)) (Reg.operands [.xmm 0, .gpr 7, .gpr 0] [])) #v[23, 55, 0]
    (.letOp (n := 58) (.out (π.pc code 45) (addR64Imm8Effect (π.pc code 45) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (addR64Imm8Effect (π.pc code 45) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1c)) s ((π.pc code 40) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 40) 8 (.sib 4 none 0 (.d8 0x1c)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 41) (movR32Imm32Effect (π.pc code 41) 5 0 0xffffffe8) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR32Imm32Effect (π.pc code 41) 5 0 0xffffffe8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 56), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (movR32M32LowEffect (π.pc code 29) 1 (.sib 4 none 0 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 29) (ForAllInputs (DataLoadPre (π.pc code 29) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1c)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 29) 1 (.sib 4 none 0 (.d8 0x1c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 30) (leaR64Effect (π.pc code 30) 7 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (leaR64Effect (π.pc code 30) 7 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 31) (addR32R32Effect (π.pc code 31) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[6, 0]
    (.letOp (n := 60) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (addR32R32Effect (π.pc code 31) 2 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 0]
    (.letOp (n := 61) (.out (π.pc code 32) (leaR32Effect (π.pc code 32) 4 2 (.sib 14 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14, .gpr 3] []) (.reg (.gpr 2))) #v[14, 3]
    (.letOp (n := 62) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (leaR32Effect (π.pc code 32) 4 2 (.sib 14 (some 3) 0 .none)) (Reg.operands [.gpr 14, .gpr 3] [])) #v[14, 3]
    (.letOp (n := 63) (.out (π.pc code 33) (subR32R32Effect (π.pc code 33) 2 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 3] []) (.reg (.gpr 1))) #v[55, 3]
    (.letOp (n := 64) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (subR32R32Effect (π.pc code 33) 2 1 3) (Reg.operands [.gpr 1, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 65) (.out (π.pc code 34) (movsxdR64R32Effect (π.pc code 34) 3 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movsxdR64R32Effect (π.pc code 34) 3 0 1) (Reg.operands [.gpr 1] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 35) (leaR64Effect (π.pc code 35) 8 (.sib 7 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7, .gpr 0] []) (.reg (.gpr 8))) #v[57, 65]
    (.letOp (n := 68) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (leaR64Effect (π.pc code 35) 8 (.sib 7 (some 0) 2 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[57, 65]
    (.letOp (n := 69) (.out (π.pc code 36) (leaR64Effect (π.pc code 36) 7 (.sib 4 none 0 (.d32 0xa0))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (leaR64Effect (π.pc code 36) 7 (.sib 4 none 0 (.d32 0xa0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.out (π.pc code 37) (xorR32R32Effect (π.pc code 37) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 72) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (xorR32R32Effect (π.pc code 37) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 73) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 38) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 38) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[69, 4]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 71), (1, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 69), (8, 67), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (leaR32Effect (π.pc code 18) 3 2 (.base 6 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (leaR32Effect (π.pc code 18) 3 2 (.base 6 (.d8 0xfd))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 19) (movsxdR64R32Effect (π.pc code 19) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movsxdR64R32Effect (π.pc code 19) 3 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 20) (sarR32Effect (π.pc code 20) 3 2 31) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (sarR32Effect (π.pc code 20) 3 2 31) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 21) (imulR64R64Imm32Effect (π.pc code 21) 7 0 0 0x2aaaaaab) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (imulR64R64Imm32Effect (π.pc code 21) 7 0 0 0x2aaaaaab) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 22) (sarR64Effect (π.pc code 22) 4 0 34) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (sarR64Effect (π.pc code 22) 4 0 34) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 23) (subR32R32Effect (π.pc code 23) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[63, 59]
    (.letOp (n := 66) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (subR32R32Effect (π.pc code 23) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[63, 59]
    (.letOp (n := 67) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x1c)) s ((π.pc code 24) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 24) 0 (.sib 4 none 0 (.d8 0x1c))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[65, 4]
    (.letOp (n := 68) (.out (π.pc code 25) (addR32Imm8Effect (π.pc code 25) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (addR32Imm8Effect (π.pc code 25) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 70) (.out (π.pc code 26) (leaR32Effect (π.pc code 26) 7 2 (.abs (some 0) 2 0x0)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[68]
    (.letOp (n := 71) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (leaR32Effect (π.pc code 26) 7 2 (.abs (some 0) 2 0x0)) (Reg.operands [.gpr 0] [])) #v[68]
    (.letOp (n := 72) (.out (π.pc code 27) (subR32R32Effect (π.pc code 27) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[68, 70]
    (.letOp (n := 73) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (subR32R32Effect (π.pc code 27) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[68, 70]
    (.letOp (n := 74) (.out (π.pc code 28) (shlR32Effect (π.pc code 28) 3 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[72]
    (.letOp (n := 75) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (shlR32Effect (π.pc code 28) 3 0 3) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[72]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 74), (2, 70), (3, 3), (4, 4), (5, 5), (6, 6), (9, 9), (11, 11), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (leaR32Effect (π.pc code 9) 3 3 (.base 1 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 1] []) (.reg (.gpr 3))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (leaR32Effect (π.pc code 9) 3 3 (.base 1 (.d8 0xff))) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 10) (subR64Imm32Effect (π.pc code 10) 4 0x288) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64Imm32Effect (π.pc code 10) 4 0x288) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 11) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 11) 6 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 57]
    (.letOp (n := 60) (.out (π.pc code 12) (movR32R32Effect (π.pc code 12) 2 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 61) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32R32Effect (π.pc code 12) 2 6 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 62) (.out (π.pc code 13) (movsxdR64R32Effect (π.pc code 13) 3 2 8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 8] []) (.reg (.gpr 2))) #v[8]
    (.letOp (n := 63) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movsxdR64R32Effect (π.pc code 13) 3 2 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 64) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 14) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 14) 2 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[62, 57]
    (.letOp (n := 65) (.out (π.pc code 15) (movR32M32Effect (π.pc code 15) 14 (.sib 0 (some 2) 2 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0, .gpr 2] []) (.reg (.gpr 14))) #v[0, 62]
    (.letOp (n := 66) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.sib 0 (some 2) 2 .none) s ((π.pc code 15) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 15) 14 (.sib 0 (some 2) 2 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 62]
    (.letOp (n := 67) (.out (π.pc code 16) (cmpR32Imm8Effect (π.pc code 16) 3 6 0xec) (EffectPart.reads (.flag .SF) [.gpr 6] []) (.flag .SF)) #v[60]
    (.letOp (n := 68) (.out (π.pc code 16) (cmpR32Imm8Effect (π.pc code 16) 3 6 0xec) (EffectPart.reads (.flag .OF) [.gpr 6] []) (.flag .OF)) #v[60]
    (.letOp (n := 69) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (cmpR32Imm8Effect (π.pc code 16) 3 6 0xec) (Reg.operands [.gpr 6] [])) #v[60]
    (.letOp (n := 70) (.pure (condOp 12)) #v[67, 68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 62), (3, 55), (4, 57), (5, 5), (6, 60), (8, 8), (9, 9), (11, 11), (14, 65), (20, 67), (21, 68), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 62), (3, 55), (4, 57), (5, 5), (6, 60), (8, 8), (9, 9), (11, 11), (14, 65), (20, 67), (21, 68), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (leaR64Effect (π.pc code 1) 0 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (leaR64Effect (π.pc code 1) 0 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (movR32R32Effect (π.pc code 2) 3 9 1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 1] []) (.reg (.gpr 9))) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR32R32Effect (π.pc code 2) 3 9 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[61, 13]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[61, 13]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[63, 12]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[63, 12]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 71), (5, 69), (6, 6), (7, 7), (8, 8), (9, 59), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) .nil .nil) (.node (b95 π) .nil .nil)) (.node (b47 π) (.node (b79 π) .nil .nil) (.node
    (b111 π) .nil .nil))) (.node (b23 π) (.node (b39 π) (.node (b71 π) .nil .nil) (.node
    (b103 π) .nil .nil)) (.node (b55 π) (.node (b87 π) .nil .nil) (.node (b119 π) .nil .nil))))
    (.node (b11 π) (.node (b19 π) (.node (b35 π) (.node (b67 π) .nil .nil) (.node
    (b99 π) .nil .nil)) (.node (b51 π) (.node (b83 π) .nil .nil) (.node (b115 π) .nil .nil)))
    (.node (b27 π) (.node (b43 π) (.node (b75 π) .nil .nil) (.node (b107 π) .nil .nil)) (.node
    (b59 π) (.node (b91 π) .nil .nil) .nil)))) (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node
    (b33 π) (.node (b65 π) .nil .nil) (.node (b97 π) .nil .nil)) (.node (b49 π) (.node
    (b81 π) .nil .nil) (.node (b113 π) .nil .nil))) (.node (b25 π) (.node (b41 π) (.node
    (b73 π) .nil .nil) (.node (b105 π) .nil .nil)) (.node (b57 π) (.node (b89 π) .nil .nil) (.node
    (b121 π) .nil .nil)))) (.node (b13 π) (.node (b21 π) (.node (b37 π) (.node (b69 π) .nil .nil)
    (.node (b101 π) .nil .nil)) (.node (b53 π) (.node (b85 π) .nil .nil) (.node
    (b117 π) .nil .nil))) (.node (b29 π) (.node (b45 π) (.node (b77 π) .nil .nil) (.node
    (b109 π) .nil .nil)) (.node (b61 π) (.node (b93 π) .nil .nil) .nil))))) (.node (b2 π) (.node
    (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) (.node (b64 π) .nil .nil) (.node
    (b96 π) .nil .nil)) (.node (b48 π) (.node (b80 π) .nil .nil) (.node (b112 π) .nil .nil)))
    (.node (b24 π) (.node (b40 π) (.node (b72 π) .nil .nil) (.node (b104 π) .nil .nil)) (.node
    (b56 π) (.node (b88 π) .nil .nil) (.node (b120 π) .nil .nil)))) (.node (b12 π) (.node (b20 π)
    (.node (b36 π) (.node (b68 π) .nil .nil) (.node (b100 π) .nil .nil)) (.node (b52 π) (.node
    (b84 π) .nil .nil) (.node (b116 π) .nil .nil))) (.node (b28 π) (.node (b44 π) (.node
    (b76 π) .nil .nil) (.node (b108 π) .nil .nil)) (.node (b60 π) (.node
    (b92 π) .nil .nil) .nil)))) (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node (b34 π) (.node
    (b66 π) .nil .nil) (.node (b98 π) .nil .nil)) (.node (b50 π) (.node (b82 π) .nil .nil) (.node
    (b114 π) .nil .nil))) (.node (b26 π) (.node (b42 π) (.node (b74 π) .nil .nil) (.node
    (b106 π) .nil .nil)) (.node (b58 π) (.node (b90 π) .nil .nil) (.node (b122 π) .nil .nil))))
    (.node (b14 π) (.node (b22 π) (.node (b38 π) (.node (b70 π) .nil .nil) (.node
    (b102 π) .nil .nil)) (.node (b54 π) (.node (b86 π) .nil .nil) (.node (b118 π) .nil .nil)))
    (.node (b30 π) (.node (b46 π) (.node (b78 π) .nil .nil) (.node (b110 π) .nil .nil)) (.node
    (b62 π) (.node (b94 π) .nil .nil) .nil))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__rem_pio2_large", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x410fc0 : Nat := 0
noncomputable abbrev block_0x410fd7 : Nat := 1
noncomputable abbrev block_0x410ff8 : Nat := 2
noncomputable abbrev block_0x411021 : Nat := 3
noncomputable abbrev block_0x41104c : Nat := 4
noncomputable abbrev block_0x411060 : Nat := 5
noncomputable abbrev block_0x41106e : Nat := 6
noncomputable abbrev block_0x411072 : Nat := 7
noncomputable abbrev block_0x41107c : Nat := 8
noncomputable abbrev block_0x411088 : Nat := 9
noncomputable abbrev block_0x4110c0 : Nat := 10
noncomputable abbrev block_0x4110d6 : Nat := 11
noncomputable abbrev block_0x4110da : Nat := 12
noncomputable abbrev block_0x4110e8 : Nat := 13
noncomputable abbrev block_0x4110ed : Nat := 14
noncomputable abbrev block_0x4110f8 : Nat := 15
noncomputable abbrev block_0x411119 : Nat := 16
noncomputable abbrev block_0x411153 : Nat := 17
noncomputable abbrev block_0x41115b : Nat := 18
noncomputable abbrev block_0x41116b : Nat := 19
noncomputable abbrev block_0x411185 : Nat := 20
noncomputable abbrev block_0x4111bd : Nat := 21
noncomputable abbrev block_0x4111db : Nat := 22
noncomputable abbrev block_0x4111f5 : Nat := 23
noncomputable abbrev block_0x411203 : Nat := 24
noncomputable abbrev block_0x411209 : Nat := 25
noncomputable abbrev block_0x411222 : Nat := 26
noncomputable abbrev block_0x41122b : Nat := 27
noncomputable abbrev block_0x411238 : Nat := 28
noncomputable abbrev block_0x41123a : Nat := 29
noncomputable abbrev block_0x41124b : Nat := 30
noncomputable abbrev block_0x411254 : Nat := 31
noncomputable abbrev block_0x411259 : Nat := 32
noncomputable abbrev block_0x41126b : Nat := 33
noncomputable abbrev block_0x41127b : Nat := 34
noncomputable abbrev block_0x411289 : Nat := 35
noncomputable abbrev block_0x41129e : Nat := 36
noncomputable abbrev block_0x4112aa : Nat := 37
noncomputable abbrev block_0x4112b5 : Nat := 38
noncomputable abbrev block_0x4112be : Nat := 39
noncomputable abbrev block_0x4112d2 : Nat := 40
noncomputable abbrev block_0x4112db : Nat := 41
noncomputable abbrev block_0x4112e7 : Nat := 42
noncomputable abbrev block_0x4112ed : Nat := 43
noncomputable abbrev block_0x4112f1 : Nat := 44
noncomputable abbrev block_0x4112fa : Nat := 45
noncomputable abbrev block_0x411303 : Nat := 46
noncomputable abbrev block_0x41130c : Nat := 47
noncomputable abbrev block_0x411325 : Nat := 48
noncomputable abbrev block_0x41134b : Nat := 49
noncomputable abbrev block_0x411373 : Nat := 50
noncomputable abbrev block_0x411383 : Nat := 51
noncomputable abbrev block_0x41138e : Nat := 52
noncomputable abbrev block_0x4113a1 : Nat := 53
noncomputable abbrev block_0x4113c0 : Nat := 54
noncomputable abbrev block_0x4113cd : Nat := 55
noncomputable abbrev block_0x4113d2 : Nat := 56
noncomputable abbrev block_0x4113da : Nat := 57
noncomputable abbrev block_0x4113f0 : Nat := 58
noncomputable abbrev block_0x4113f4 : Nat := 59
noncomputable abbrev block_0x4113ff : Nat := 60
noncomputable abbrev block_0x411426 : Nat := 61
noncomputable abbrev block_0x411440 : Nat := 62
noncomputable abbrev block_0x411456 : Nat := 63
noncomputable abbrev block_0x41145a : Nat := 64
noncomputable abbrev block_0x411468 : Nat := 65
noncomputable abbrev block_0x41146d : Nat := 66
noncomputable abbrev block_0x411489 : Nat := 67
noncomputable abbrev block_0x41148c : Nat := 68
noncomputable abbrev block_0x4114af : Nat := 69
noncomputable abbrev block_0x4114bb : Nat := 70
noncomputable abbrev block_0x4114c2 : Nat := 71
noncomputable abbrev block_0x4114cd : Nat := 72
noncomputable abbrev block_0x4114e4 : Nat := 73
noncomputable abbrev block_0x411503 : Nat := 74
noncomputable abbrev block_0x411521 : Nat := 75
noncomputable abbrev block_0x411540 : Nat := 76
noncomputable abbrev block_0x41157a : Nat := 77
noncomputable abbrev block_0x4115a0 : Nat := 78
noncomputable abbrev block_0x4115bc : Nat := 79
noncomputable abbrev block_0x4115c0 : Nat := 80
noncomputable abbrev block_0x4115e0 : Nat := 81
noncomputable abbrev block_0x4115f3 : Nat := 82
noncomputable abbrev block_0x4115f8 : Nat := 83
noncomputable abbrev block_0x4115fc : Nat := 84
noncomputable abbrev block_0x411611 : Nat := 85
noncomputable abbrev block_0x411616 : Nat := 86
noncomputable abbrev block_0x41161e : Nat := 87
noncomputable abbrev block_0x411627 : Nat := 88
noncomputable abbrev block_0x41162f : Nat := 89
noncomputable abbrev block_0x41163d : Nat := 90
noncomputable abbrev block_0x41163f : Nat := 91
noncomputable abbrev block_0x411646 : Nat := 92
noncomputable abbrev block_0x41165d : Nat := 93
noncomputable abbrev block_0x411666 : Nat := 94
noncomputable abbrev block_0x41166a : Nat := 95
noncomputable abbrev block_0x41166e : Nat := 96
noncomputable abbrev block_0x411676 : Nat := 97
noncomputable abbrev block_0x41167f : Nat := 98
noncomputable abbrev block_0x411697 : Nat := 99
noncomputable abbrev block_0x4116a0 : Nat := 100
noncomputable abbrev block_0x4116a4 : Nat := 101
noncomputable abbrev block_0x4116ac : Nat := 102
noncomputable abbrev block_0x4116b4 : Nat := 103
noncomputable abbrev block_0x4116d6 : Nat := 104
noncomputable abbrev block_0x4116e4 : Nat := 105
noncomputable abbrev block_0x4116e9 : Nat := 106
noncomputable abbrev block_0x4116f2 : Nat := 107
noncomputable abbrev block_0x4116f6 : Nat := 108
noncomputable abbrev block_0x4116fe : Nat := 109
noncomputable abbrev block_0x41170d : Nat := 110
noncomputable abbrev block_0x411732 : Nat := 111
noncomputable abbrev block_0x41173a : Nat := 112
noncomputable abbrev block_0x41173c : Nat := 113
noncomputable abbrev block_0x411762 : Nat := 114
noncomputable abbrev block_0x41176c : Nat := 115
noncomputable abbrev block_0x411776 : Nat := 116
noncomputable abbrev block_0x41177b : Nat := 117
noncomputable abbrev block_0x411785 : Nat := 118
noncomputable abbrev block_0x41178a : Nat := 119
noncomputable abbrev block_0x41179d : Nat := 120
noncomputable abbrev block_0x4117aa : Nat := 121
noncomputable abbrev block_0x4117bc : Nat := 122

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 123 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 123 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__rem_pio2_large
