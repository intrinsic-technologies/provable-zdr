/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bswap
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Dec
import X86Proofs.Lift.Generated.Footprints.Inc
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_400980

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x55, 0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x53, 0x48, 0x83, 0xEC, 0x28, 0x66, 0x90,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0xFC, 0x74, 0xF5, 0x49, 0x89, 0xC6, 0x48, 0x3D,
    0xFF, 0xFF, 0xFF, 0x7F, 0x76, 0x0F, 0x48, 0x83, 0xC4, 0x28, 0x5B, 0x41, 0x5C, 0x41, 0x5D, 0x41,
    0x5E, 0x41, 0x5F, 0x5D, 0xC3, 0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7,
    0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00, 0xBB, 0x10, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x7C, 0x24,
    0x10, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x4C, 0x89, 0xF7, 0x4C, 0x89, 0xFE, 0x48, 0x89, 0xDA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83,
    0xF8, 0xFC, 0x74, 0xEC, 0x48, 0x85, 0xC0, 0x7E, 0xAD, 0x48, 0x39, 0xC3, 0x72, 0xA8, 0x49, 0x01,
    0xC7, 0x48, 0x29, 0xC3, 0x75, 0xDA, 0x48, 0xB8, 0x4D, 0x41, 0x52, 0x4B, 0x45, 0x52, 0x0A, 0x00,
    0x48, 0x33, 0x44, 0x24, 0x18, 0x48, 0xB9, 0x5A, 0x44, 0x52, 0x2D, 0x45, 0x49, 0x46, 0x2D, 0x48,
    0x33, 0x4C, 0x24, 0x10, 0x48, 0x09, 0xC1, 0x0F, 0x85, 0x79, 0xFF, 0xFF, 0xFF, 0xC6, 0x44, 0x24,
    0x08, 0x00, 0x48, 0x8D, 0x5C, 0x24, 0x08, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xBA, 0x01, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xF7, 0x48, 0x89, 0xDE, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xF8, 0xFC, 0x74, 0xEA, 0x48, 0x83, 0xF8, 0x02, 0x0F, 0x83, 0x46, 0xFF, 0xFF, 0xFF,
    0x48, 0x85, 0xC0, 0x0F, 0x85, 0x3D, 0xFF, 0xFF, 0xFF, 0x4C, 0x89, 0xF7, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x85, 0xC0, 0x0F, 0x88, 0x2C, 0xFF, 0xFF, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x85, 0xC0, 0x0F, 0x89, 0x1E, 0xFF, 0xFF, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8,
    0xFC, 0x74, 0xF5, 0x48, 0x3D, 0xFF, 0xFF, 0xFF, 0x7F, 0x0F, 0x87, 0x07, 0xFF, 0xFF, 0xFF, 0x49,
    0x89, 0xC6, 0xBF, 0x28, 0x23, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xA8, 0x01, 0x0F, 0x85,
    0xF2, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0xD7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x84, 0xC0, 0x0F, 0x85,
    0xE2, 0xFE, 0xFF, 0xFF, 0xBF, 0x88, 0x13, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83,
    0xF8, 0x01, 0x0F, 0x84, 0xCE, 0xFE, 0xFF, 0xFF, 0x49, 0x89, 0xD7, 0x4C, 0x89, 0x35, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x89, 0x15, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x05, 0x71, 0x40, 0x00, 0x48, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0xFE, 0xFF, 0x00, 0x00, 0x48,
    0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0xFE, 0xFF, 0x00, 0x00, 0x48, 0xC7, 0x05, 0x00, 0x00, 0x00,
    0x00, 0xF4, 0x9F, 0x07, 0x00, 0x48, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0xE8, 0xA1, 0x07, 0x00,
    0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0x48, 0xC7, 0x05, 0x00, 0x00, 0x00,
    0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0x48, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xFF, 0xFF,
    0x48, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0x48, 0xC7, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x01, 0x48, 0xC7, 0x44,
    0x24, 0x08, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0xDC, 0x41, 0xBD, 0x08, 0x00, 0x00, 0x00, 0x90,
    0x4C, 0x89, 0xFF, 0x4C, 0x89, 0xE6, 0x4C, 0x89, 0xEA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83,
    0xF8, 0xFC, 0x74, 0xEC, 0x48, 0x85, 0xC0, 0x0F, 0x8E, 0x19, 0xFE, 0xFF, 0xFF, 0x49, 0x39, 0xC5,
    0x0F, 0x82, 0x10, 0xFE, 0xFF, 0xFF, 0x49, 0x01, 0xC4, 0x49, 0x29, 0xC5, 0x75, 0xD2, 0x0F, 0xB6,
    0x44, 0x24, 0x0A, 0xC1, 0xE0, 0x10, 0x0F, 0xB7, 0x4C, 0x24, 0x08, 0x09, 0xC1, 0x81, 0xF9, 0x5A,
    0x47, 0x31, 0x00, 0x0F, 0x85, 0xED, 0xFD, 0xFF, 0xFF, 0x8B, 0x44, 0x24, 0x0C, 0x89, 0x44, 0x24,
    0x04, 0x41, 0x89, 0xC6, 0x41, 0x0F, 0xCE, 0x44, 0x0F, 0xB6, 0x64, 0x24, 0x0B, 0x41, 0x8D, 0x44,
    0x24, 0xFF, 0x83, 0xF8, 0x05, 0x77, 0x1A, 0xFF, 0x24, 0xC5, 0x00, 0x70, 0x40, 0x00, 0x81, 0x7C,
    0x24, 0x04, 0x00, 0x00, 0x00, 0x20, 0x0F, 0x84, 0xD1, 0x00, 0x00, 0x00, 0xE9, 0xB5, 0xFD, 0xFF,
    0xFF, 0x41, 0x8D, 0x84, 0x24, 0x7F, 0xFF, 0xFF, 0xFF, 0x83, 0xF8, 0x04, 0x0F, 0x87, 0xA4, 0xFD,
    0xFF, 0xFF, 0xFF, 0x24, 0xC5, 0x30, 0x70, 0x40, 0x00, 0x41, 0x81, 0xFE, 0x01, 0x30, 0x00, 0x00,
    0x0F, 0x82, 0xB4, 0x00, 0x00, 0x00, 0xE9, 0x8B, 0xFD, 0xFF, 0xFF, 0x81, 0x7C, 0x24, 0x04, 0x00,
    0x00, 0x00, 0x1B, 0x0F, 0x84, 0x94, 0x00, 0x00, 0x00, 0xE9, 0x78, 0xFD, 0xFF, 0xFF, 0x81, 0x7C,
    0x24, 0x04, 0x00, 0x00, 0x04, 0x18, 0x0F, 0x84, 0x81, 0x00, 0x00, 0x00, 0xE9, 0x65, 0xFD, 0xFF,
    0xFF, 0x80, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x02, 0x75, 0x5B, 0x81, 0x3D, 0x00, 0x00, 0x00, 0x00,
    0xAC, 0x1A, 0x00, 0x00, 0xB8, 0x10, 0x00, 0x10, 0x00, 0xB9, 0x10, 0x41, 0x0A, 0x00, 0x48, 0x0F,
    0x44, 0xC1, 0x44, 0x39, 0xF0, 0x74, 0x56, 0xE9, 0x3A, 0xFD, 0xFF, 0xFF, 0x81, 0x7C, 0x24, 0x04,
    0x00, 0x00, 0x00, 0x61, 0x74, 0x47, 0xE9, 0x2B, 0xFD, 0xFF, 0xFF, 0x81, 0x7C, 0x24, 0x04, 0x00,
    0x00, 0x36, 0x39, 0x74, 0x38, 0xE9, 0x1C, 0xFD, 0xFF, 0xFF, 0x81, 0x7C, 0x24, 0x04, 0x00, 0x00,
    0x00, 0x15, 0x74, 0x29, 0xE9, 0x0D, 0xFD, 0xFF, 0xFF, 0x83, 0x7C, 0x24, 0x04, 0x00, 0x74, 0x1D,
    0xE9, 0x01, 0xFD, 0xFF, 0xFF, 0x81, 0x7C, 0x24, 0x04, 0x00, 0x0A, 0x41, 0x10, 0x74, 0x0E, 0x81,
    0x7C, 0x24, 0x04, 0x00, 0x10, 0x00, 0x10, 0x0F, 0x85, 0xE9, 0xFC, 0xFF, 0xFF, 0x41, 0x81, 0xFE,
    0x11, 0x00, 0x10, 0x00, 0x0F, 0x83, 0xAA, 0x04, 0x00, 0x00, 0x83, 0x7C, 0x24, 0x04, 0x00, 0x74,
    0x3F, 0x4C, 0x8B, 0x2D, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC5, 0xC0, 0x10, 0x45, 0x00, 0x4D,
    0x89, 0xF7, 0x4C, 0x89, 0xEF, 0x48, 0x89, 0xEE, 0x4C, 0x89, 0xFA, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xF8, 0xFC, 0x74, 0xEC, 0x48, 0x85, 0xC0, 0x0F, 0x8E, 0xA7, 0xFC, 0xFF, 0xFF, 0x49,
    0x39, 0xC7, 0x0F, 0x82, 0x9E, 0xFC, 0xFF, 0xFF, 0x48, 0x01, 0xC5, 0x49, 0x29, 0xC7, 0x75, 0xD2,
    0x0F, 0xB6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0x03, 0x0F, 0x87, 0x3B, 0x03, 0x00,
    0x00, 0xFF, 0x24, 0xC5, 0x58, 0x70, 0x40, 0x00, 0x41, 0x83, 0xFC, 0x01, 0x0F, 0x85, 0x2A, 0x03,
    0x00, 0x00, 0x48, 0xC7, 0xC7, 0x40, 0xE0, 0x44, 0x00, 0x48, 0xC7, 0xC6, 0x08, 0xE0, 0x44, 0x00,
    0xBA, 0x01, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xF1, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0,
    0x0F, 0x88, 0x50, 0xFC, 0xFF, 0xFF, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0x5A, 0x47, 0x31, 0x81,
    0x89, 0xC1, 0x0F, 0xC9, 0x89, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x78, 0x08, 0x48, 0x3D,
    0x3A, 0x36, 0x00, 0x00, 0x0F, 0x83, 0x09, 0x04, 0x00, 0x00, 0x48, 0x8B, 0x3D]

noncomputable def bytes1 : List UInt8 :=
  [0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC6, 0xE1, 0x10, 0x55, 0x00, 0x4C, 0x89, 0xFA, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x4C, 0x39, 0xF8, 0x0F, 0x84, 0xF1, 0x02, 0x00, 0x00, 0xE9, 0x08, 0xFC, 0xFF,
    0xFF, 0x41, 0x83, 0xFC, 0x03, 0x0F, 0x85, 0xB4, 0x02, 0x00, 0x00, 0x48, 0xC7, 0xC7, 0x40, 0xE0,
    0x44, 0x00, 0x48, 0xC7, 0xC6, 0x08, 0xE0, 0x44, 0x00, 0xBA, 0x03, 0x00, 0x00, 0x00, 0x4C, 0x89,
    0xF1, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x83, 0x7C, 0x24, 0x04, 0x00, 0x74, 0x50, 0x4C, 0x89, 0xF2,
    0x48, 0xC7, 0xC1, 0xC0, 0x10, 0x45, 0x00, 0x48, 0x83, 0xE2, 0x07, 0x74, 0x0B, 0xC6, 0x01, 0x00,
    0x48, 0xFF, 0xC1, 0x48, 0xFF, 0xCA, 0x75, 0xF5, 0x41, 0x83, 0xFE, 0x08, 0x72, 0x2F, 0x49, 0x8D,
    0x96, 0xC0, 0x10, 0x45, 0x00, 0xC6, 0x01, 0x00, 0xC6, 0x41, 0x01, 0x00, 0xC6, 0x41, 0x02, 0x00,
    0xC6, 0x41, 0x03, 0x00, 0xC6, 0x41, 0x04, 0x00, 0xC6, 0x41, 0x05, 0x00, 0xC6, 0x41, 0x06, 0x00,
    0xC6, 0x41, 0x07, 0x00, 0x48, 0x83, 0xC1, 0x08, 0x48, 0x39, 0xD1, 0x75, 0xD8, 0x48, 0x85, 0xC0,
    0x0F, 0x88, 0x28, 0x03, 0x00, 0x00, 0x80, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x03, 0x0F, 0x85, 0x5A,
    0x02, 0x00, 0x00, 0x48, 0xC7, 0xC7, 0x40, 0xE0, 0x44, 0x00, 0x48, 0xC7, 0xC6, 0x08, 0xE0, 0x44,
    0x00, 0xBA, 0x85, 0x00, 0x00, 0x00, 0x31, 0xC9, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0,
    0x0F, 0x88, 0x53, 0xFB, 0xFF, 0xFF, 0x48, 0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xBA, 0x1D, 0x00,
    0x00, 0x00, 0x48, 0xC7, 0xC6, 0xE1, 0x10, 0x55, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83,
    0xF8, 0x1D, 0x0F, 0x84, 0x15, 0x02, 0x00, 0x00, 0xE9, 0x2C, 0xFB, 0xFF, 0xFF, 0x44, 0x89, 0xE0,
    0x83, 0xC8, 0x04, 0x83, 0xF8, 0x06, 0x0F, 0x85, 0xD3, 0x01, 0x00, 0x00, 0x48, 0xC7, 0xC7, 0x40,
    0xE0, 0x44, 0x00, 0x48, 0xC7, 0xC6, 0x08, 0xE0, 0x44, 0x00, 0x44, 0x89, 0xE2, 0x4C, 0x89, 0xF1,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x0F, 0x88, 0x5A, 0x01, 0x00, 0x00, 0x41, 0x83,
    0xFC, 0x06, 0x0F, 0x84, 0xF1, 0xFA, 0xFF, 0xFF, 0x48, 0xC7, 0xC7, 0x40, 0xE0, 0x44, 0x00, 0x48,
    0xC7, 0xC6, 0x08, 0xE0, 0x44, 0x00, 0xBA, 0x82, 0x00, 0x00, 0x00, 0x31, 0xC9, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x85, 0xC0, 0x0F, 0x88, 0xCE, 0xFA, 0xFF, 0xFF, 0x83, 0x7C, 0x24, 0x04, 0x00,
    0x74, 0x50, 0x4C, 0x89, 0xF1, 0x48, 0xC7, 0xC0, 0xC0, 0x10, 0x45, 0x00, 0x48, 0x83, 0xE1, 0x07,
    0x74, 0x0B, 0xC6, 0x00, 0x00, 0x48, 0xFF, 0xC0, 0x48, 0xFF, 0xC9, 0x75, 0xF5, 0x41, 0x83, 0xFE,
    0x08, 0x72, 0x2F, 0x49, 0x8D, 0x8E, 0xC0, 0x10, 0x45, 0x00, 0xC6, 0x00, 0x00, 0xC6, 0x40, 0x01,
    0x00, 0xC6, 0x40, 0x02, 0x00, 0xC6, 0x40, 0x03, 0x00, 0xC6, 0x40, 0x04, 0x00, 0xC6, 0x40, 0x05,
    0x00, 0xC6, 0x40, 0x06, 0x00, 0xC6, 0x40, 0x07, 0x00, 0x48, 0x83, 0xC0, 0x08, 0x48, 0x39, 0xC8,
    0x75, 0xD8, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0x8B,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x10, 0x4C, 0x8D, 0x7C, 0x24, 0x10, 0xBF,
    0x01, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xFE, 0x31, 0xD2, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83,
    0xF8, 0xFC, 0x74, 0xEB, 0x48, 0x85, 0xC0, 0x0F, 0x88, 0x3C, 0xFA, 0xFF, 0xFF, 0x48, 0x8B, 0x3D,
    0x00, 0x00, 0x00, 0x00, 0xBA, 0x41, 0x36, 0x00, 0x00, 0x48, 0xC7, 0xC6, 0xE1, 0x10, 0x55, 0x00,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x3D, 0x41, 0x36, 0x00, 0x00, 0x0F, 0x85, 0x18, 0xFA, 0xFF,
    0xFF, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0xFF, 0x0F, 0x84, 0x07, 0xFA,
    0xFF, 0xFF, 0x48, 0xFF, 0xC0, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0xE9, 0xDC, 0x00, 0x00,
    0x00, 0x41, 0x83, 0xFC, 0x04, 0x0F, 0x85, 0xA4, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC7, 0x40, 0xE0,
    0x44, 0x00, 0x48, 0xC7, 0xC6, 0x08, 0xE0, 0x44, 0x00, 0xBA, 0x04, 0x00, 0x00, 0x00, 0x4C, 0x89,
    0xF1, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x0F, 0x88, 0x6F, 0x01, 0x00, 0x00, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0xFC, 0x74, 0xF5, 0x48, 0x3D, 0xFF, 0xFF, 0xFF, 0x7F,
    0x0F, 0x87, 0x58, 0x01, 0x00, 0x00, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x02, 0xE9, 0x85, 0x00, 0x00, 0x00, 0x83, 0x7C, 0x24, 0x04, 0x00, 0x74, 0x50, 0x4C,
    0x89, 0xF1, 0x48, 0xC7, 0xC0, 0xC0, 0x10, 0x45, 0x00, 0x48, 0x83, 0xE1, 0x07, 0x74, 0x0B, 0xC6,
    0x00, 0x00, 0x48, 0xFF, 0xC0, 0x48, 0xFF, 0xC9, 0x75, 0xF5, 0x41, 0x83, 0xFE, 0x08, 0x72, 0x2F,
    0x49, 0x8D, 0x8E, 0xC0, 0x10, 0x45, 0x00, 0xC6, 0x00, 0x00, 0xC6, 0x40, 0x01, 0x00, 0xC6, 0x40,
    0x02, 0x00, 0xC6, 0x40, 0x03, 0x00, 0xC6, 0x40, 0x04, 0x00, 0xC6, 0x40, 0x05, 0x00, 0xC6, 0x40,
    0x06, 0x00, 0xC6, 0x40, 0x07, 0x00, 0x48, 0x83, 0xC0, 0x08, 0x48, 0x39, 0xC8, 0x75, 0xD8, 0xB8,
    0x5A, 0x47, 0x31, 0x84, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x3D, 0x00, 0x00,
    0x00, 0x00, 0xBA, 0x08, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC6, 0xE1, 0x10, 0x55, 0x00, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0x08, 0x0F, 0x85, 0x1C, 0xF9, 0xFF, 0xFF, 0x48, 0xC7, 0xC0,
    0xE1, 0x10, 0x55, 0x00, 0xC6, 0x00, 0x00, 0xC6, 0x40, 0x01, 0x00, 0xC6, 0x40, 0x02, 0x00, 0xC6,
    0x40, 0x03, 0x00, 0xC6, 0x40, 0x04, 0x00, 0xC6, 0x40, 0x05, 0x00, 0xC6, 0x40, 0x06, 0x00, 0xC6,
    0x40, 0x07, 0x00, 0xC6, 0x40, 0x08, 0x00, 0xC6, 0x40, 0x09, 0x00, 0xC6, 0x40, 0x0A, 0x00, 0xC6,
    0x40, 0x0B, 0x00, 0xC6, 0x40, 0x0C, 0x00, 0xC6, 0x40, 0x0D, 0x00, 0xC6, 0x40, 0x0E, 0x00, 0xC6,
    0x40, 0x0F, 0x00, 0xC6, 0x40, 0x10, 0x00, 0xC6, 0x40, 0x11, 0x00, 0xC6, 0x40, 0x12, 0x00, 0x48,
    0x83, 0xC0, 0x13, 0x48, 0x3D, 0x22, 0x47, 0x55, 0x00, 0x75, 0xA9, 0x83, 0x7C, 0x24, 0x04, 0x00,
    0x74, 0x50, 0x4C, 0x89, 0xF1, 0x48, 0xC7, 0xC0, 0xC0, 0x10, 0x45, 0x00, 0x48, 0x83, 0xE1, 0x07,
    0x74, 0x0B, 0xC6, 0x00, 0x00, 0x48, 0xFF, 0xC0, 0x48, 0xFF, 0xC9, 0x75, 0xF5, 0x41, 0x83, 0xFE,
    0x08, 0x72, 0x2F, 0x49, 0x8D, 0x8E, 0xC0, 0x10, 0x45, 0x00, 0xC6, 0x00, 0x00, 0xC6, 0x40, 0x01,
    0x00, 0xC6, 0x40, 0x02, 0x00, 0xC6, 0x40, 0x03, 0x00, 0xC6, 0x40, 0x04, 0x00, 0xC6, 0x40, 0x05,
    0x00, 0xC6, 0x40, 0x06, 0x00, 0xC6, 0x40, 0x07, 0x00, 0x48, 0x83, 0xC0, 0x08, 0x48, 0x39, 0xC8,
    0x75, 0xD8, 0x4C, 0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x12, 0xFA, 0xFF, 0xFF, 0xB8, 0x5A,
    0x47, 0x31, 0x84, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x3D, 0x00, 0x00, 0x00,
    0x00, 0xBA, 0x08, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC6, 0xE1, 0x10, 0x55, 0x00, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xE9, 0x32, 0xF8, 0xFF, 0xFF, 0xBA, 0x10, 0x00, 0x10, 0x00, 0x31, 0xFF, 0x4C, 0x89]

noncomputable def bytes2 : List UInt8 :=
  [0xF6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBA, 0x41, 0x36, 0x00, 0x00, 0x31, 0xFF, 0x4C, 0x89, 0xFE,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1, bytes2].flatten
  instrs := [(0x0, 1), (0x1, 2), (0x3, 2), (0x5, 2), (0x7, 2), (0x9, 1), (0xa, 4), (0xe, 2),
    (0x10, 5), (0x15, 4), (0x19, 2), (0x1b, 3), (0x1e, 6), (0x24, 2), (0x26, 4), (0x2a, 1),
    (0x2b, 2), (0x2d, 2), (0x2f, 2), (0x31, 2), (0x33, 1), (0x34, 1), (0x35, 9), (0x3e, 9),
    (0x47, 5), (0x4c, 5), (0x51, 15), (0x60, 3), (0x63, 3), (0x66, 3), (0x69, 5), (0x6e, 4),
    (0x72, 2), (0x74, 3), (0x77, 2), (0x79, 3), (0x7c, 2), (0x7e, 3), (0x81, 3), (0x84, 2),
    (0x86, 10), (0x90, 5), (0x95, 10), (0x9f, 5), (0xa4, 3), (0xa7, 6), (0xad, 5), (0xb2, 5),
    (0xb7, 9), (0xc0, 5), (0xc5, 3), (0xc8, 3), (0xcb, 5), (0xd0, 4), (0xd4, 2), (0xd6, 4),
    (0xda, 6), (0xe0, 3), (0xe3, 6), (0xe9, 3), (0xec, 5), (0xf1, 3), (0xf4, 6), (0xfa, 5),
    (0xff, 3), (0x102, 6), (0x108, 5), (0x10d, 4), (0x111, 2), (0x113, 6), (0x119, 6), (0x11f, 3),
    (0x122, 5), (0x127, 5), (0x12c, 2), (0x12e, 6), (0x134, 3), (0x137, 5), (0x13c, 2), (0x13e, 6),
    (0x144, 5), (0x149, 5), (0x14e, 4), (0x152, 6), (0x158, 3), (0x15b, 7), (0x162, 7), (0x169, 11),
    (0x174, 11), (0x17f, 11), (0x18a, 11), (0x195, 11), (0x1a0, 10), (0x1aa, 11), (0x1b5, 11),
    (0x1c0, 11), (0x1cb, 11), (0x1d6, 7), (0x1dd, 9), (0x1e6, 3), (0x1e9, 6), (0x1ef, 1),
    (0x1f0, 3), (0x1f3, 3), (0x1f6, 3), (0x1f9, 5), (0x1fe, 4), (0x202, 2), (0x204, 3), (0x207, 6),
    (0x20d, 3), (0x210, 6), (0x216, 3), (0x219, 3), (0x21c, 2), (0x21e, 5), (0x223, 3), (0x226, 5),
    (0x22b, 2), (0x22d, 6), (0x233, 6), (0x239, 4), (0x23d, 4), (0x241, 3), (0x244, 3), (0x247, 6),
    (0x24d, 5), (0x252, 3), (0x255, 2), (0x257, 7), (0x25e, 8), (0x266, 6), (0x26c, 5), (0x271, 8),
    (0x279, 3), (0x27c, 6), (0x282, 7), (0x289, 7), (0x290, 6), (0x296, 5), (0x29b, 8), (0x2a3, 6),
    (0x2a9, 5), (0x2ae, 8), (0x2b6, 6), (0x2bc, 5), (0x2c1, 7), (0x2c8, 2), (0x2ca, 10), (0x2d4, 5),
    (0x2d9, 5), (0x2de, 4), (0x2e2, 3), (0x2e5, 2), (0x2e7, 5), (0x2ec, 8), (0x2f4, 2), (0x2f6, 5),
    (0x2fb, 8), (0x303, 2), (0x305, 5), (0x30a, 8), (0x312, 2), (0x314, 5), (0x319, 5), (0x31e, 2),
    (0x320, 5), (0x325, 8), (0x32d, 2), (0x32f, 8), (0x337, 6), (0x33d, 7), (0x344, 6), (0x34a, 5),
    (0x34f, 2), (0x351, 7), (0x358, 7), (0x35f, 3), (0x362, 3), (0x365, 3), (0x368, 3), (0x36b, 5),
    (0x370, 4), (0x374, 2), (0x376, 3), (0x379, 6), (0x37f, 3), (0x382, 6), (0x388, 3), (0x38b, 3),
    (0x38e, 2), (0x390, 7), (0x397, 4), (0x39b, 6), (0x3a1, 7), (0x3a8, 4), (0x3ac, 6), (0x3b2, 7),
    (0x3b9, 7), (0x3c0, 5), (0x3c5, 3), (0x3c8, 5), (0x3cd, 3), (0x3d0, 6), (0x3d6, 10), (0x3e0, 2),
    (0x3e2, 2), (0x3e4, 6), (0x3ea, 4), (0x3ee, 6), (0x3f4, 6), (0x3fa, 7), (0x401, 7), (0x408, 3),
    (0x40b, 5), (0x410, 3), (0x413, 6), (0x419, 5), (0x41e, 4), (0x422, 6), (0x428, 7), (0x42f, 7),
    (0x436, 5), (0x43b, 3), (0x43e, 5), (0x443, 5), (0x448, 2), (0x44a, 3), (0x44d, 7), (0x454, 4),
    (0x458, 2), (0x45a, 3), (0x45d, 3), (0x460, 3), (0x463, 2), (0x465, 4), (0x469, 2), (0x46b, 7),
    (0x472, 3), (0x475, 4), (0x479, 4), (0x47d, 4), (0x481, 4), (0x485, 4), (0x489, 4), (0x48d, 4),
    (0x491, 4), (0x495, 3), (0x498, 2), (0x49a, 3), (0x49d, 6), (0x4a3, 7), (0x4aa, 6), (0x4b0, 7),
    (0x4b7, 7), (0x4be, 5), (0x4c3, 2), (0x4c5, 5), (0x4ca, 3), (0x4cd, 6), (0x4d3, 7), (0x4da, 5),
    (0x4df, 7), (0x4e6, 5), (0x4eb, 4), (0x4ef, 6), (0x4f5, 5), (0x4fa, 3), (0x4fd, 3), (0x500, 3),
    (0x503, 6), (0x509, 7), (0x510, 7), (0x517, 3), (0x51a, 3), (0x51d, 5), (0x522, 3), (0x525, 6),
    (0x52b, 4), (0x52f, 6), (0x535, 7), (0x53c, 7), (0x543, 5), (0x548, 2), (0x54a, 5), (0x54f, 3),
    (0x552, 6), (0x558, 5), (0x55d, 2), (0x55f, 3), (0x562, 7), (0x569, 4), (0x56d, 2), (0x56f, 3),
    (0x572, 3), (0x575, 3), (0x578, 2), (0x57a, 4), (0x57e, 2), (0x580, 7), (0x587, 3), (0x58a, 4),
    (0x58e, 4), (0x592, 4), (0x596, 4), (0x59a, 4), (0x59e, 4), (0x5a2, 4), (0x5a6, 4), (0x5aa, 3),
    (0x5ad, 2), (0x5af, 7), (0x5b6, 5), (0x5bb, 7), (0x5c2, 5), (0x5c7, 5), (0x5cc, 5), (0x5d1, 3),
    (0x5d4, 2), (0x5d6, 5), (0x5db, 4), (0x5df, 2), (0x5e1, 3), (0x5e4, 6), (0x5ea, 7), (0x5f1, 5),
    (0x5f6, 7), (0x5fd, 5), (0x602, 6), (0x608, 6), (0x60e, 7), (0x615, 4), (0x619, 6), (0x61f, 3),
    (0x622, 7), (0x629, 5), (0x62e, 4), (0x632, 6), (0x638, 7), (0x63f, 7), (0x646, 5), (0x64b, 3),
    (0x64e, 5), (0x653, 3), (0x656, 6), (0x65c, 5), (0x661, 4), (0x665, 2), (0x667, 6), (0x66d, 6),
    (0x673, 6), (0x679, 7), (0x680, 5), (0x685, 5), (0x68a, 2), (0x68c, 3), (0x68f, 7), (0x696, 4),
    (0x69a, 2), (0x69c, 3), (0x69f, 3), (0x6a2, 3), (0x6a5, 2), (0x6a7, 4), (0x6ab, 2), (0x6ad, 7),
    (0x6b4, 3), (0x6b7, 4), (0x6bb, 4), (0x6bf, 4), (0x6c3, 4), (0x6c7, 4), (0x6cb, 4), (0x6cf, 4),
    (0x6d3, 4), (0x6d7, 3), (0x6da, 2), (0x6dc, 5), (0x6e1, 7), (0x6e8, 7), (0x6ef, 5), (0x6f4, 7),
    (0x6fb, 5), (0x700, 4), (0x704, 6), (0x70a, 7), (0x711, 3), (0x714, 4), (0x718, 4), (0x71c, 4),
    (0x720, 4), (0x724, 4), (0x728, 4), (0x72c, 4), (0x730, 4), (0x734, 4), (0x738, 4), (0x73c, 4),
    (0x740, 4), (0x744, 4), (0x748, 4), (0x74c, 4), (0x750, 4), (0x754, 4), (0x758, 4), (0x75c, 4),
    (0x760, 6), (0x766, 2), (0x768, 5), (0x76d, 2), (0x76f, 3), (0x772, 7), (0x779, 4), (0x77d, 2),
    (0x77f, 3), (0x782, 3), (0x785, 3), (0x788, 2), (0x78a, 4), (0x78e, 2), (0x790, 7), (0x797, 3),
    (0x79a, 4), (0x79e, 4), (0x7a2, 4), (0x7a6, 4), (0x7aa, 4), (0x7ae, 4), (0x7b2, 4), (0x7b6, 4),
    (0x7ba, 3), (0x7bd, 2), (0x7bf, 7), (0x7c6, 5), (0x7cb, 5), (0x7d0, 7), (0x7d7, 7), (0x7de, 5),
    (0x7e3, 7), (0x7ea, 5), (0x7ef, 5), (0x7f4, 5), (0x7f9, 2), (0x7fb, 3), (0x7fe, 5), (0x803, 5),
    (0x808, 2), (0x80a, 3), (0x80d, 5), (0x812, 10)]
  relocs := [⟨0x11, .plt32, "f_400370", (-4)⟩, ⟨0x6a, .plt32, "f_4000c0", (-4)⟩,
    ⟨0xcc, .plt32, "f_4000c0", (-4)⟩, ⟨0xed, .plt32, "f_400220", (-4)⟩,
    ⟨0xfb, .plt32, "f_4002e0", (-4)⟩, ⟨0x109, .plt32, "f_400390", (-4)⟩,
    ⟨0x128, .plt32, "f_400510", (-4)⟩, ⟨0x138, .plt32, "f_400560", (-4)⟩,
    ⟨0x14a, .plt32, "f_400510", (-4)⟩, ⟨0x15e, .pc32, "*ABS*", 4513796⟩,
    ⟨0x165, .pc32, "*ABS*", 4513804⟩, ⟨0x16c, .pc32, "*ABS*", 4513808⟩,
    ⟨0x177, .pc32, "*ABS*", 4513816⟩, ⟨0x182, .pc32, "*ABS*", 4513824⟩,
    ⟨0x18d, .pc32, "*ABS*", 4513832⟩, ⟨0x198, .pc32, "*ABS*", 4513840⟩,
    ⟨0x1a2, .pc32, "*ABS*", 5574868⟩, ⟨0x1ad, .pc32, "*ABS*", 4526200⟩,
    ⟨0x1b8, .pc32, "*ABS*", 4526208⟩, ⟨0x1c3, .pc32, "*ABS*", 4526216⟩,
    ⟨0x1ce, .pc32, "*ABS*", 4526224⟩, ⟨0x1d8, .pc32, "*ABS*", 4513788⟩,
    ⟨0x1fa, .plt32, "f_4000c0", (-4)⟩, ⟨0x2c3, .pc32, "*ABS*", 5574875⟩,
    ⟨0x2cc, .pc32, "*ABS*", 5574864⟩, ⟨0x354, .pc32, "*ABS*", 4513804⟩,
    ⟨0x36c, .plt32, "f_4000c0", (-4)⟩, ⟨0x393, .pc32, "*ABS*", 5574876⟩,
    ⟨0x3c9, .plt32, "f_400014", (-4)⟩, ⟨0x3d8, .pc32, "*ABS*", 5574873⟩,
    ⟨0x3e6, .pc32, "*ABS*", 5574881⟩, ⟨0x3fd, .pc32, "*ABS*", 4513804⟩,
    ⟨0x40c, .plt32, "f_400160", (-4)⟩, ⟨0x43f, .plt32, "f_400014", (-4)⟩,
    ⟨0x4a5, .pc32, "*ABS*", 5574875⟩, ⟨0x4c6, .plt32, "f_400014", (-4)⟩,
    ⟨0x4d6, .pc32, "*ABS*", 4513804⟩, ⟨0x4e7, .plt32, "f_400160", (-4)⟩,
    ⟨0x51e, .plt32, "f_400014", (-4)⟩, ⟨0x54b, .plt32, "f_400014", (-4)⟩,
    ⟨0x5b2, .pc32, "*ABS*", 4526260⟩, ⟨0x5be, .pc32, "*ABS*", 4526252⟩,
    ⟨0x5d7, .plt32, "f_400330", (-4)⟩, ⟨0x5ed, .pc32, "*ABS*", 4513804⟩,
    ⟨0x5fe, .plt32, "f_400160", (-4)⟩, ⟨0x611, .pc32, "*ABS*", 5574860⟩,
    ⟨0x625, .pc32, "*ABS*", 5574860⟩, ⟨0x64f, .plt32, "f_400014", (-4)⟩,
    ⟨0x65d, .plt32, "f_4003b0", (-4)⟩, ⟨0x675, .pc32, "*ABS*", 5574872⟩,
    ⟨0x67b, .pc32, "*ABS*", 5574875⟩, ⟨0x6e4, .pc32, "*ABS*", 5574877⟩,
    ⟨0x6eb, .pc32, "*ABS*", 4513804⟩, ⟨0x6fc, .plt32, "f_400160", (-4)⟩,
    ⟨0x7c2, .pc32, "*ABS*", 4513804⟩, ⟨0x7d3, .pc32, "*ABS*", 5574877⟩,
    ⟨0x7da, .pc32, "*ABS*", 4513804⟩, ⟨0x7eb, .plt32, "f_400160", (-4)⟩,
    ⟨0x7ff, .plt32, "f_405e40", (-4)⟩, ⟨0x80e, .plt32, "f_405e40", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x5 (.node 0xe (.node 0x2a (.node 0x6e (.node 0xfa
    (.node 0x252 (.node 0x4be .nil .nil) (.node 0x700 .nil .nil)) (.node 0x390
    (.node 0x5d6 .nil .nil) (.node 0x80a .nil .nil))) (.node 0x1c0 (.node 0x303
    (.node 0x558 .nil .nil) (.node 0x782 .nil .nil)) (.node 0x43b (.node 0x679 .nil .nil) .nil)))
    (.node 0xb2 (.node 0x13e (.node 0x2ae (.node 0x509 .nil .nil) (.node 0x744 .nil .nil))
    (.node 0x3e4 (.node 0x629 .nil .nil) .nil)) (.node 0x210 (.node 0x351 (.node 0x592 .nil .nil)
    (.node 0x7bd .nil .nil)) (.node 0x475 (.node 0x6b7 .nil .nil) .nil)))) (.node 0x3e (.node 0x84
    (.node 0x11f (.node 0x27c (.node 0x4e6 .nil .nil) (.node 0x724 .nil .nil)) (.node 0x3c0
    (.node 0x5fd .nil .nil) .nil)) (.node 0x1f3 (.node 0x325 (.node 0x575 .nil .nil)
    (.node 0x79e .nil .nil)) (.node 0x45a (.node 0x69c .nil .nil) .nil))) (.node 0xd6 (.node 0x169
    (.node 0x2de (.node 0x52f .nil .nil) (.node 0x766 .nil .nil)) (.node 0x410
    (.node 0x653 .nil .nil) .nil)) (.node 0x22d (.node 0x374 (.node 0x5af .nil .nil)
    (.node 0x7ea .nil .nil)) (.node 0x495 (.node 0x6d7 .nil .nil) .nil))))) (.node 0x1b
    (.node 0x31 (.node 0x79 (.node 0x10d (.node 0x266 (.node 0x4cd .nil .nil)
    (.node 0x714 .nil .nil)) (.node 0x3a8 (.node 0x5e4 .nil .nil) .nil)) (.node 0x1e6 (.node 0x314
    (.node 0x569 .nil .nil) (.node 0x78e .nil .nil)) (.node 0x44a (.node 0x68c .nil .nil) .nil)))
    (.node 0xc8 (.node 0x152 (.node 0x2c8 (.node 0x51d .nil .nil) (.node 0x754 .nil .nil))
    (.node 0x3fa (.node 0x63f .nil .nil) .nil)) (.node 0x21e (.node 0x365 (.node 0x5a2 .nil .nil)
    (.node 0x7d0 .nil .nil)) (.node 0x485 (.node 0x6c7 .nil .nil) .nil)))) (.node 0x60 (.node 0x9f
    (.node 0x12e (.node 0x296 (.node 0x4fa .nil .nil) (.node 0x734 .nil .nil)) (.node 0x3d0
    (.node 0x615 .nil .nil) .nil)) (.node 0x202 (.node 0x33d (.node 0x580 .nil .nil)
    (.node 0x7ae .nil .nil)) (.node 0x465 (.node 0x6a7 .nil .nil) .nil))) (.node 0xe9 (.node 0x195
    (.node 0x2ec (.node 0x548 .nil .nil) (.node 0x772 .nil .nil)) (.node 0x422
    (.node 0x665 .nil .nil) .nil)) (.node 0x241 (.node 0x382 (.node 0x5c7 .nil .nil)
    (.node 0x7fb .nil .nil)) (.node 0x4a3 (.node 0x6e8 .nil .nil) .nil)))))) (.node 0x9
    (.node 0x15 (.node 0x2d (.node 0x74 (.node 0x102 (.node 0x257 (.node 0x4c5 .nil .nil)
    (.node 0x70a .nil .nil)) (.node 0x39b (.node 0x5df .nil .nil) (.node 0x812 .nil .nil)))
    (.node 0x1d6 (.node 0x30a (.node 0x55f .nil .nil) (.node 0x788 .nil .nil)) (.node 0x443
    (.node 0x685 .nil .nil) .nil))) (.node 0xc0 (.node 0x149 (.node 0x2bc (.node 0x517 .nil .nil)
    (.node 0x74c .nil .nil)) (.node 0x3ee (.node 0x632 .nil .nil) .nil)) (.node 0x219 (.node 0x35f
    (.node 0x59a .nil .nil) (.node 0x7c6 .nil .nil)) (.node 0x47d (.node 0x6bf .nil .nil) .nil))))
    (.node 0x4c (.node 0x90 (.node 0x127 (.node 0x289 (.node 0x4ef .nil .nil)
    (.node 0x72c .nil .nil)) (.node 0x3c8 (.node 0x608 .nil .nil) .nil)) (.node 0x1f9 (.node 0x32f
    (.node 0x57a .nil .nil) (.node 0x7a6 .nil .nil)) (.node 0x460 (.node 0x6a2 .nil .nil) .nil)))
    (.node 0xe0 (.node 0x17f (.node 0x2e5 (.node 0x53c .nil .nil) (.node 0x76d .nil .nil))
    (.node 0x419 (.node 0x65c .nil .nil) .nil)) (.node 0x239 (.node 0x379 (.node 0x5bb .nil .nil)
    (.node 0x7f4 .nil .nil)) (.node 0x49a (.node 0x6dc .nil .nil) .nil))))) (.node 0x24
    (.node 0x34 (.node 0x7e (.node 0x113 (.node 0x271 (.node 0x4da .nil .nil)
    (.node 0x71c .nil .nil)) (.node 0x3b2 (.node 0x5f1 .nil .nil) .nil)) (.node 0x1ef (.node 0x31e
    (.node 0x56f .nil .nil) (.node 0x797 .nil .nil)) (.node 0x454 (.node 0x696 .nil .nil) .nil)))
    (.node 0xd0 (.node 0x15b (.node 0x2d4 (.node 0x525 .nil .nil) (.node 0x75c .nil .nil))
    (.node 0x408 (.node 0x64b .nil .nil) .nil)) (.node 0x226 (.node 0x36b (.node 0x5aa .nil .nil)
    (.node 0x7de .nil .nil)) (.node 0x48d (.node 0x6cf .nil .nil) .nil)))) (.node 0x66 (.node 0xa7
    (.node 0x137 (.node 0x2a3 (.node 0x500 .nil .nil) (.node 0x73c .nil .nil)) (.node 0x3e0
    (.node 0x61f .nil .nil) .nil)) (.node 0x207 (.node 0x34a (.node 0x58a .nil .nil)
    (.node 0x7b6 .nil .nil)) (.node 0x46b (.node 0x6ad .nil .nil) .nil))) (.node 0xf1 (.node 0x1aa
    (.node 0x2f6 (.node 0x54f .nil .nil) (.node 0x77d .nil .nil)) (.node 0x42f
    (.node 0x66d .nil .nil) .nil)) (.node 0x247 (.node 0x38b (.node 0x5d1 .nil .nil)
    (.node 0x803 .nil .nil)) (.node 0x4b0 (.node 0x6f4 .nil .nil) .nil))))))) (.node 0x3
    (.node 0x7 (.node 0x10 (.node 0x2b (.node 0x72 (.node 0xff (.node 0x255
    (.node 0x4c3 .nil .nil) (.node 0x704 .nil .nil)) (.node 0x397 (.node 0x5db .nil .nil)
    (.node 0x80d .nil .nil))) (.node 0x1cb (.node 0x305 (.node 0x55d .nil .nil)
    (.node 0x785 .nil .nil)) (.node 0x43e (.node 0x680 .nil .nil) .nil))) (.node 0xb7 (.node 0x144
    (.node 0x2b6 (.node 0x510 .nil .nil) (.node 0x748 .nil .nil)) (.node 0x3ea
    (.node 0x62e .nil .nil) .nil)) (.node 0x216 (.node 0x358 (.node 0x596 .nil .nil)
    (.node 0x7bf .nil .nil)) (.node 0x479 (.node 0x6bb .nil .nil) .nil)))) (.node 0x47 (.node 0x86
    (.node 0x122 (.node 0x282 (.node 0x4eb .nil .nil) (.node 0x728 .nil .nil)) (.node 0x3c5
    (.node 0x602 .nil .nil) .nil)) (.node 0x1f6 (.node 0x32d (.node 0x578 .nil .nil)
    (.node 0x7a2 .nil .nil)) (.node 0x45d (.node 0x69f .nil .nil) .nil))) (.node 0xda (.node 0x174
    (.node 0x2e2 (.node 0x535 .nil .nil) (.node 0x768 .nil .nil)) (.node 0x413
    (.node 0x656 .nil .nil) .nil)) (.node 0x233 (.node 0x376 (.node 0x5b6 .nil .nil)
    (.node 0x7ef .nil .nil)) (.node 0x498 (.node 0x6da .nil .nil) .nil))))) (.node 0x1e
    (.node 0x33 (.node 0x7c (.node 0x111 (.node 0x26c (.node 0x4d3 .nil .nil)
    (.node 0x718 .nil .nil)) (.node 0x3ac (.node 0x5ea .nil .nil) .nil)) (.node 0x1e9 (.node 0x319
    (.node 0x56d .nil .nil) (.node 0x790 .nil .nil)) (.node 0x44d (.node 0x68f .nil .nil) .nil)))
    (.node 0xcb (.node 0x158 (.node 0x2ca (.node 0x522 .nil .nil) (.node 0x758 .nil .nil))
    (.node 0x401 (.node 0x646 .nil .nil) .nil)) (.node 0x223 (.node 0x368 (.node 0x5a6 .nil .nil)
    (.node 0x7d7 .nil .nil)) (.node 0x489 (.node 0x6cb .nil .nil) .nil)))) (.node 0x63 (.node 0xa4
    (.node 0x134 (.node 0x29b (.node 0x4fd .nil .nil) (.node 0x738 .nil .nil)) (.node 0x3d6
    (.node 0x619 .nil .nil) .nil)) (.node 0x204 (.node 0x344 (.node 0x587 .nil .nil)
    (.node 0x7b2 .nil .nil)) (.node 0x469 (.node 0x6ab .nil .nil) .nil))) (.node 0xec (.node 0x1a0
    (.node 0x2f4 (.node 0x54a .nil .nil) (.node 0x779 .nil .nil)) (.node 0x428
    (.node 0x667 .nil .nil) .nil)) (.node 0x244 (.node 0x388 (.node 0x5cc .nil .nil)
    (.node 0x7fe .nil .nil)) (.node 0x4aa (.node 0x6ef .nil .nil) .nil)))))) (.node 0xa
    (.node 0x19 (.node 0x2f (.node 0x77 (.node 0x108 (.node 0x25e (.node 0x4ca .nil .nil)
    (.node 0x711 .nil .nil)) (.node 0x3a1 (.node 0x5e1 .nil .nil) .nil)) (.node 0x1dd (.node 0x312
    (.node 0x562 .nil .nil) (.node 0x78a .nil .nil)) (.node 0x448 (.node 0x68a .nil .nil) .nil)))
    (.node 0xc5 (.node 0x14e (.node 0x2c1 (.node 0x51a .nil .nil) (.node 0x750 .nil .nil))
    (.node 0x3f4 (.node 0x638 .nil .nil) .nil)) (.node 0x21c (.node 0x362 (.node 0x59e .nil .nil)
    (.node 0x7cb .nil .nil)) (.node 0x481 (.node 0x6c3 .nil .nil) .nil)))) (.node 0x51 (.node 0x95
    (.node 0x12c (.node 0x290 (.node 0x4f5 .nil .nil) (.node 0x730 .nil .nil)) (.node 0x3cd
    (.node 0x60e .nil .nil) .nil)) (.node 0x1fe (.node 0x337 (.node 0x57e .nil .nil)
    (.node 0x7aa .nil .nil)) (.node 0x463 (.node 0x6a5 .nil .nil) .nil))) (.node 0xe3 (.node 0x18a
    (.node 0x2e7 (.node 0x543 .nil .nil) (.node 0x76f .nil .nil)) (.node 0x41e
    (.node 0x661 .nil .nil) .nil)) (.node 0x23d (.node 0x37f (.node 0x5c2 .nil .nil)
    (.node 0x7f9 .nil .nil)) (.node 0x49d (.node 0x6e1 .nil .nil) .nil))))) (.node 0x26
    (.node 0x35 (.node 0x81 (.node 0x119 (.node 0x279 (.node 0x4df .nil .nil)
    (.node 0x720 .nil .nil)) (.node 0x3b9 (.node 0x5f6 .nil .nil) .nil)) (.node 0x1f0 (.node 0x320
    (.node 0x572 .nil .nil) (.node 0x79a .nil .nil)) (.node 0x458 (.node 0x69a .nil .nil) .nil)))
    (.node 0xd4 (.node 0x162 (.node 0x2d9 (.node 0x52b .nil .nil) (.node 0x760 .nil .nil))
    (.node 0x40b (.node 0x64e .nil .nil) .nil)) (.node 0x22b (.node 0x370 (.node 0x5ad .nil .nil)
    (.node 0x7e3 .nil .nil)) (.node 0x491 (.node 0x6d3 .nil .nil) .nil)))) (.node 0x69 (.node 0xad
    (.node 0x13c (.node 0x2a9 (.node 0x503 .nil .nil) (.node 0x740 .nil .nil)) (.node 0x3e2
    (.node 0x622 .nil .nil) .nil)) (.node 0x20d (.node 0x34f (.node 0x58e .nil .nil)
    (.node 0x7ba .nil .nil)) (.node 0x472 (.node 0x6b4 .nil .nil) .nil))) (.node 0xf4 (.node 0x1b5
    (.node 0x2fb (.node 0x552 .nil .nil) (.node 0x77f .nil .nil)) (.node 0x436
    (.node 0x673 .nil .nil) .nil)) (.node 0x24d (.node 0x38e (.node 0x5d4 .nil .nil)
    (.node 0x808 .nil .nil)) (.node 0x4b7 (.node 0x6fb .nil .nil) .nil))))))))
  firsts := (.node 0x0 (.node 0x8 (.node 0xb (.node 0x1f (.node 0x37 (.node 0x62 (.node 0xab
    (.node 0x16e .nil .nil) .nil) (.node 0x10b .nil .nil)) (.node 0x8e (.node 0xd9
    (.node 0x1c1 .nil .nil) .nil) (.node 0x144 .nil .nil))) (.node 0x45 (.node 0x81 (.node 0xbf
    (.node 0x1a2 .nil .nil) .nil) (.node 0x125 .nil .nil)) (.node 0x9e (.node 0xee .nil .nil)
    (.node 0x15a .nil .nil)))) (.node 0x28 (.node 0x3f (.node 0x6e (.node 0xb6
    (.node 0x182 .nil .nil) .nil) (.node 0x118 .nil .nil)) (.node 0x94 (.node 0xe3 .nil .nil)
    (.node 0x150 .nil .nil))) (.node 0x4e (.node 0x88 (.node 0xca (.node 0x1b2 .nil .nil) .nil)
    (.node 0x137 .nil .nil)) (.node 0xa4 (.node 0x102 .nil .nil) (.node 0x163 .nil .nil)))))
    (.node 0x16 (.node 0x23 (.node 0x3b (.node 0x6a (.node 0xaf (.node 0x17f .nil .nil) .nil)
    (.node 0x114 .nil .nil)) (.node 0x91 (.node 0xdc .nil .nil) (.node 0x14a .nil .nil)))
    (.node 0x4a (.node 0x84 (.node 0xc3 (.node 0x1a5 .nil .nil) .nil) (.node 0x12b .nil .nil))
    (.node 0xa1 (.node 0xfb .nil .nil) (.node 0x15e .nil .nil)))) (.node 0x31 (.node 0x42
    (.node 0x73 (.node 0xba (.node 0x19a .nil .nil) .nil) (.node 0x11f .nil .nil)) (.node 0x9b
    (.node 0xeb .nil .nil) (.node 0x157 .nil .nil))) (.node 0x52 (.node 0x8b (.node 0xd3
    (.node 0x1b9 .nil .nil) .nil) (.node 0x140 .nil .nil)) (.node 0xa7 (.node 0x108 .nil .nil)
    (.node 0x16b .nil .nil)))))) (.node 0x9 (.node 0xe (.node 0x21 (.node 0x39 (.node 0x66
    (.node 0xad (.node 0x179 .nil .nil) .nil) (.node 0x10f .nil .nil)) (.node 0x8f
    (.node 0xda .nil .nil) (.node 0x148 .nil .nil))) (.node 0x47 (.node 0x82 (.node 0xc2
    (.node 0x1a4 .nil .nil) .nil) (.node 0x129 .nil .nil)) (.node 0xa0 (.node 0xf9 .nil .nil)
    (.node 0x15c .nil .nil)))) (.node 0x2e (.node 0x40 (.node 0x70 (.node 0xb8
    (.node 0x198 .nil .nil) .nil) (.node 0x11d .nil .nil)) (.node 0x9a (.node 0xe7 .nil .nil)
    (.node 0x152 .nil .nil))) (.node 0x50 (.node 0x89 (.node 0xcc (.node 0x1b8 .nil .nil) .nil)
    (.node 0x13c .nil .nil)) (.node 0xa6 (.node 0x104 .nil .nil) (.node 0x167 .nil .nil)))))
    (.node 0x1b (.node 0x25 (.node 0x3d (.node 0x6c (.node 0xb2 (.node 0x181 .nil .nil) .nil)
    (.node 0x116 .nil .nil)) (.node 0x92 (.node 0xe1 .nil .nil) (.node 0x14d .nil .nil)))
    (.node 0x4c (.node 0x85 (.node 0xc5 (.node 0x1b0 .nil .nil) .nil) (.node 0x12c .nil .nil))
    (.node 0xa3 (.node 0xfd .nil .nil) (.node 0x161 .nil .nil)))) (.node 0x35 (.node 0x43
    (.node 0x79 (.node 0xbc (.node 0x19e .nil .nil) .nil) (.node 0x121 .nil .nil)) (.node 0x9d
    (.node 0xed .nil .nil) (.node 0x159 .nil .nil))) (.node 0x54 (.node 0x8c (.node 0xd7
    (.node 0x1bd .nil .nil) .nil) (.node 0x142 .nil .nil)) (.node 0xa9 (.node 0x10a .nil .nil)
    (.node 0x16d .nil .nil)))))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩

noncomputable def counts_b131_1 : List Nat := [2, 1]

noncomputable def counts_b131 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2] ++ counts_b131_1

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 1] (.node [3] (.node [2, 3, 1] (.node [2, 1] (.node [2, 1]
    (.node [1, 2, 2, 1] (.node [2, 1] (.node [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 1] .nil .nil)) (.node [0] (.node [0] (.node [1] .nil .nil) .nil)
    (.node [2, 2, 2, 3] .nil .nil))) (.node [3, 1] (.node [2] (.node [2, 3, 1]
    (.node [2, 1] .nil .nil) .nil) (.node [1, 2, 3, 1] .nil .nil)) (.node [2, 1]
    (.node [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1] .nil .nil) (.node [2, 1] .nil .nil))))
    (.node [2, 2, 2, 2, 3, 1] (.node [3] (.node [2, 1] (.node [2, 1]
    (.node counts_b131 .nil .nil) .nil) (.node [2, 2, 2, 2, 3] .nil .nil))
    (.node [2, 2, 2, 2, 2, 1] (.node [2, 2, 3, 1] .nil .nil) (.node [2, 1] .nil .nil)))
    (.node [2, 1] (.node [2] (.node [2, 1] (.node [2, 1, 2, 2, 2, 3] .nil .nil) .nil)
    (.node [2, 1, 2, 1, 2] .nil .nil)) (.node [2, 1] (.node [2, 1] .nil .nil)
    (.node [2, 2, 3, 1] .nil .nil))))) (.node [1, 1, 2, 2, 1] (.node [2, 1] (.node [2, 3]
    (.node [2, 1] (.node [2, 2, 2] (.node [2, 1] .nil .nil) .nil) (.node [2, 1] .nil .nil))
    (.node [0] (.node [2, 2, 2, 2, 3] .nil .nil) (.node [2, 2, 1] .nil .nil))) (.node [2, 1]
    (.node [0] (.node [2, 1] (.node [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1] .nil .nil) .nil)
    (.node [2] .nil .nil)) (.node [2, 1] (.node [2, 1] .nil .nil) (.node [1, 1, 0] .nil .nil))))
    (.node [2, 2, 2, 3] (.node [3] (.node [2, 2, 2, 2, 2, 1] (.node [2, 1]
    (.node [2, 2, 3, 1] .nil .nil) .nil) (.node [2, 1] .nil .nil)) (.node [2, 1]
    (.node [2, 1] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 1] (.node [0]
    (.node [2, 2, 2, 3] (.node [2, 2, 2, 3] .nil .nil) .nil) (.node [2, 1] .nil .nil))
    (.node [2, 1] (.node [2, 1] .nil .nil) (.node [2, 1] .nil .nil)))))) (.node [2, 1]
    (.node [2, 3, 3, 3, 3, 3, 3, 3] (.node [4, 1] (.node [2, 1] (.node [2, 2, 2, 3] (.node [2, 1]
    (.node [2, 1, 2, 2, 2, 3] .nil .nil) .nil) (.node [2, 2, 2, 2, 3] .nil .nil)) (.node [2, 1]
    (.node [2, 1] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 2, 3] (.node [2, 1] (.node [2]
    (.node [2] .nil .nil) .nil) (.node [2, 1] .nil .nil)) (.node [0] (.node [2, 1] .nil .nil)
    (.node [3, 1] .nil .nil)))) (.node [1, 2, 1] (.node [2, 1] (.node [2, 3, 1] (.node [4, 1]
    (.node [2, 1] .nil .nil) .nil) (.node [2, 1] .nil .nil)) (.node [0]
    (.node [1, 2, 3, 1] .nil .nil) (.node [2, 2, 2, 2, 3] .nil .nil))) (.node [2, 3] (.node [2, 1]
    (.node [1, 2, 2, 1, 2, 2, 1] (.node [0] .nil .nil) .nil) (.node [2, 2, 2, 3] .nil .nil))
    (.node [0] (.node [2, 2, 2, 3] .nil .nil) (.node [1, 2, 3, 1] .nil .nil)))))
    (.node [2, 2, 2, 3] (.node [2, 3, 1] (.node [2, 1] (.node [4, 1] (.node [2, 2, 2, 3]
    (.node [2] .nil .nil) .nil) (.node [2, 1] .nil .nil)) (.node [2, 1] (.node [2, 1] .nil .nil)
    (.node [2, 1, 0] .nil .nil))) (.node [2, 3] (.node [2, 3, 1] (.node [2, 2, 2, 2, 3]
    (.node [2, 0] .nil .nil) .nil) (.node [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1] .nil .nil)) (.node [0]
    (.node [2, 2, 2, 2, 3] .nil .nil) (.node [2, 1] .nil .nil)))) (.node [2, 1] (.node [2, 1]
    (.node [2, 1, 2, 2, 2, 2, 3, 1] (.node [2, 3, 1] (.node [1, 2, 3, 1] .nil .nil) .nil)
    (.node [2, 2, 3, 1] .nil .nil)) (.node [0] (.node [2] .nil .nil) (.node [3] .nil .nil)))
    (.node [2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (.node [2, 1] (.node [2, 1]
    (.node [2, 2, 2, 3] .nil .nil) .nil) (.node [2, 1] .nil .nil)) (.node [2, 1]
    (.node [0] .nil .nil) (.node [2] .nil .nil)))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f3ff (.node 0x6c00807fc03ff7 (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0ffff (.node 0x6c00807fc0c33b (.node 0x6c00807fc0ff3b
    (.node 0x6c00807fc0f33b .nil .nil) .nil) (.node 0x6c00807fc0ff3a .nil .nil))
    (.node 0x6c00807fc00fd7 (.node 0x6c00807fc00fd7 (.node 0x0 .nil .nil) .nil)
    (.node 0x6c00807fc0f33b .nil .nil))) (.node 0x6c00807fc0bfff (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0ff3a (.node 0x6c00807fc0433b .nil .nil) .nil)
    (.node 0x6c00807fc0733b .nil .nil)) (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ff3f .nil .nil)
    (.node 0x6c00807fc0f3ff .nil .nil)))) (.node 0x6c00807fc0fff4 (.node 0x6c00807fc0f3ff
    (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff (.node 0x6c00807fc0433b .nil .nil) .nil)
    (.node 0x6c00807fc0ff39 .nil .nil)) (.node 0x6c00807fc0fffc (.node 0x6c00807fc0ff39 .nil .nil)
    (.node 0x6c00807fc0ff3b .nil .nil))) (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc07fff (.node 0x6c00807fc0f33a .nil .nil) .nil)
    (.node 0x6c00807fc0733a .nil .nil)) (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff .nil .nil)
    (.node 0x6c00807fc0f338 .nil .nil))))) (.node 0x6c00807fc07333 (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0f37f (.node 0x6c00807fc0ffff (.node 0x6c00807fc0531b
    (.node 0x6c00807fc04fff .nil .nil) .nil) (.node 0x6c00807fc0ffff .nil .nil))
    (.node 0x6c00807fc00fd7 (.node 0x6c00807fc0ff39 .nil .nil)
    (.node 0x6c00807fc04ffe .nil .nil))) (.node 0x6c00807fc0ffff (.node 0x6c00807fc00fd7
    (.node 0x6c00807fc0ff3b (.node 0x6c00807fc0433b .nil .nil) .nil)
    (.node 0x6c00807fc07339 .nil .nil)) (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ff3b .nil .nil)
    (.node 0x6c00807fc0433b .nil .nil)))) (.node 0x6c00807fc0f33b (.node 0x6c00807fc0f3ff
    (.node 0x6c00807fc0affc (.node 0x6c00807fc0ffff (.node 0x6c00807fc04338 .nil .nil) .nil)
    (.node 0x6c00807fc0733a .nil .nil)) (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ff3b .nil .nil)
    (.node 0x6c00807fc0f3ff .nil .nil))) (.node 0x6c00807fc04fff (.node 0x6c00807fc00fd7
    (.node 0x6c00807fc0f33b (.node 0x6c00807fc0ff3b .nil .nil) .nil)
    (.node 0x6c00807fc0ffff .nil .nil)) (.node 0x6c00807fc0ffff (.node 0x6c00807fc04fff .nil .nil)
    (.node 0x6c00807fc0f33b .nil .nil)))))) (.node 0x6c00807fc0ffff (.node 0x6c00807fc00fd7
    (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff (.node 0x6c00807fc0f33b
    (.node 0x6c00807fc0ff3b (.node 0x6c00807fc0f33a .nil .nil) .nil)
    (.node 0x6c00807fc0ff39 .nil .nil)) (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ff3b .nil .nil)
    (.node 0x6c00807fc04fff .nil .nil))) (.node 0x6c00807fc0b37f (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0ff3b (.node 0x6c00807fc04339 .nil .nil) .nil)
    (.node 0x6c00807fc0733b .nil .nil)) (.node 0x6c00807fc00fd7 (.node 0x6c00807fc0ff3b .nil .nil)
    (.node 0x6c00807fc0f33b .nil .nil)))) (.node 0x6c00807fc0f333 (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff (.node 0x6c00807fc0433b .nil .nil) .nil)
    (.node 0x6c00807fc07fff .nil .nil)) (.node 0x6c00807fc00fd7 (.node 0x6c00807fc0ff3f .nil .nil)
    (.node 0x6c00807fc0ff39 .nil .nil))) (.node 0x6c00807fc0f37f (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc07f39 (.node 0x6c00807fc00fd7 .nil .nil) .nil)
    (.node 0x6c00807fc0f33b .nil .nil)) (.node 0x6c00807fc00fd7 (.node 0x6c00807fc0f33b .nil .nil)
    (.node 0x6c00807fc0f33b .nil .nil))))) (.node 0x6c00807fc0f33b (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff (.node 0x6c00807fc0f33b
    (.node 0x6c00807fc0433a .nil .nil) .nil) (.node 0x6c00807fc0ffff .nil .nil))
    (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ff3b .nil .nil)
    (.node 0x6c00807fc0433b .nil .nil))) (.node 0x6c00807fc0f37f (.node 0x6c00807fc0fffe
    (.node 0x6c00807fc0ff39 (.node 0x6c00807fc0433b .nil .nil) .nil)
    (.node 0x6c00807fc0733b .nil .nil)) (.node 0x6c00807fc00fd7 (.node 0x6c00807fc0ff39 .nil .nil)
    (.node 0x6c00807fc0f33a .nil .nil)))) (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0affe (.node 0x6c00807fc0ff3b (.node 0x6c00807fc0433b .nil .nil) .nil)
    (.node 0x6c00807fc07338 .nil .nil)) (.node 0x6c00807fc00fd7 (.node 0x6c00807fc0ff3b .nil .nil)
    (.node 0x6c00807fc0f3ff .nil .nil))) (.node 0x6c00807fc0433f (.node 0x6c00807fc0ffff
    (.node 0x6c00807fc0cfff (.node 0x6c00807fc0ff3b .nil .nil) .nil)
    (.node 0x6c00807fc0ffff .nil .nil)) (.node 0x6c00807fc0ffff (.node 0x6c00807fc00fd7 .nil .nil)
    (.node 0x6c00807fc0f339 .nil .nil)))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b143 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 449)

@[cfg_block] noncomputable def b142 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 445) (movR32Imm32Effect (π.pc code 445) 5 2 0x3641) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 445) (fun s => s.RIP = (π.pc code 445)) (movR32Imm32Effect (π.pc code 445) 5 2 0x3641) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 446) (xorR32R32Effect (π.pc code 446) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 446) (fun s => s.RIP = (π.pc code 446)) (xorR32R32Effect (π.pc code 446) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 447) (movR64R64Effect (π.pc code 447) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 447) (fun s => s.RIP = (π.pc code 447)) (movR64R64Effect (π.pc code 447) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 448) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 449)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 448) (ForAllInputs (DataPushPre (π.pc code 448))) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 449)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 449⟩) #v[]
    (.terminate (.call ⟨.fn "f_405e40", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 61), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 143, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b141 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 441) (movR32Imm32Effect (π.pc code 441) 5 2 0x100010) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 441) (fun s => s.RIP = (π.pc code 441)) (movR32Imm32Effect (π.pc code 441) 5 2 0x100010) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 442) (xorR32R32Effect (π.pc code 442) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 442) (fun s => s.RIP = (π.pc code 442)) (xorR32R32Effect (π.pc code 442) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 443) (movR64R64Effect (π.pc code 443) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 443) (fun s => s.RIP = (π.pc code 443)) (movR64R64Effect (π.pc code 443) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 444) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 445)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 444) (ForAllInputs (DataPushPre (π.pc code 444))) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 445)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 445⟩) #v[]
    (.terminate (.call ⟨.fn "f_405e40", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 61), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 142, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b140 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 140)) 55⟩)

@[cfg_block] noncomputable def b139 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 434) (movR32Imm32Effect (π.pc code 434) 5 0 0x8431475a) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 434) (fun s => s.RIP = (π.pc code 434)) (movR32Imm32Effect (π.pc code 434) 5 0 0x8431475a) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 435) (ForAllInputs (DataStorePre (π.pc code 435) (fun s => AddrMode.addr (.rip (π.rel32 code 55)) s ((π.pc code 435) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 435) 0 (.rip (π.rel32 code 55))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 58) (.out (π.pc code 436) (movR64M64Effect (π.pc code 436) 7 (.rip (π.rel32 code 56))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 436) (ForAllInputs (DataLoadPre (π.pc code 436) (fun s => AddrMode.addr (.rip (π.rel32 code 56)) s ((π.pc code 436) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 436) 7 (.rip (π.rel32 code 56))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 437) (movR32Imm32Effect (π.pc code 437) 5 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 437) (fun s => s.RIP = (π.pc code 437)) (movR32Imm32Effect (π.pc code 437) 5 2 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 438) (movR64Imm32Effect (π.pc code 438) 6 0x5510e1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 63) (.exec (π.pc code 438) (fun s => s.RIP = (π.pc code 438)) (movR64Imm32Effect (π.pc code 438) 6 0x5510e1) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.out (π.pc code 439) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 440)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 439) (ForAllInputs (DataPushPre (π.pc code 439))) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 440)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 440⟩) #v[]
    (.terminate (.call ⟨.fn "f_400160", RegMap.args [(0, 55), (1, 1), (2, 60), (3, 3), (4, 64), (5, 5), (6, 62), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 140, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b138 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 432) (movR64M64Effect (π.pc code 432) 15 (.rip (π.rel32 code 54))) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 432) (ForAllInputs (DataLoadPre (π.pc code 432) (fun s => AddrMode.addr (.rip (π.rel32 code 54)) s ((π.pc code 432) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 432) 15 (.rip (π.rel32 code 54))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b137 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 421) (ForAllInputs (DataStorePre (π.pc code 421) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 421) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 421) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 422) (ForAllInputs (DataStorePre (π.pc code 422) (fun s => AddrMode.addr (.base 0 (.d8 0x1)) s ((π.pc code 422) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 422) (.base 0 (.d8 0x1)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 423) (ForAllInputs (DataStorePre (π.pc code 423) (fun s => AddrMode.addr (.base 0 (.d8 0x2)) s ((π.pc code 423) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 423) (.base 0 (.d8 0x2)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 424) (ForAllInputs (DataStorePre (π.pc code 424) (fun s => AddrMode.addr (.base 0 (.d8 0x3)) s ((π.pc code 424) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 424) (.base 0 (.d8 0x3)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 425) (ForAllInputs (DataStorePre (π.pc code 425) (fun s => AddrMode.addr (.base 0 (.d8 0x4)) s ((π.pc code 425) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 425) (.base 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 426) (ForAllInputs (DataStorePre (π.pc code 426) (fun s => AddrMode.addr (.base 0 (.d8 0x5)) s ((π.pc code 426) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 426) (.base 0 (.d8 0x5)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 427) (ForAllInputs (DataStorePre (π.pc code 427) (fun s => AddrMode.addr (.base 0 (.d8 0x6)) s ((π.pc code 427) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 427) (.base 0 (.d8 0x6)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 428) (ForAllInputs (DataStorePre (π.pc code 428) (fun s => AddrMode.addr (.base 0 (.d8 0x7)) s ((π.pc code 428) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 428) (.base 0 (.d8 0x7)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 429) (addR64Imm8Effect (π.pc code 429) 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 64) (.exec (π.pc code 429) (fun s => s.RIP = (π.pc code 429)) (addR64Imm8Effect (π.pc code 429) 0 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 65) (.out (π.pc code 430) (cmpR64R64Effect (π.pc code 430) 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[63, 1]
    (.letOp (n := 66) (.exec (π.pc code 430) (fun s => s.RIP = (π.pc code 430)) (cmpR64R64Effect (π.pc code 430) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[63, 1]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 137, RegMap.args [(0, 63), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 138, RegMap.args [(0, 63), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b136 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 420) (leaR64Effect (π.pc code 420) 1 (.base 14 (.d32 0x4510c0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 420) (fun s => s.RIP = (π.pc code 420)) (leaR64Effect (π.pc code 420) 1 (.base 14 (.d32 0x4510c0))) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 137, RegMap.args [(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b135 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 418) (cmpR32Imm8Effect (π.pc code 418) 4 14 0x8) (EffectPart.reads (.flag .CF) [.gpr 14] []) (.flag .CF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 418) (fun s => s.RIP = (π.pc code 418)) (cmpR32Imm8Effect (π.pc code 418) 4 14 0x8) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 138, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 136, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b134 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 414) (ForAllInputs (DataStorePre (π.pc code 414) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 414) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 414) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 415) (incR64Effect (π.pc code 415) 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 415) (fun s => s.RIP = (π.pc code 415)) (incR64Effect (π.pc code 415) 0) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 416) (decR64Effect (π.pc code 416) 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 59) (.out (π.pc code 416) (decR64Effect (π.pc code 416) 1) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 416) (fun s => s.RIP = (π.pc code 416)) (decR64Effect (π.pc code 416) 1) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[1]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 134, RegMap.args [(0, 56), (1, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 135, RegMap.args [(0, 56), (1, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b133 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 410) (movR64R64Effect (π.pc code 410) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 410) (fun s => s.RIP = (π.pc code 410)) (movR64R64Effect (π.pc code 410) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 411) (movR64Imm32Effect (π.pc code 411) 0 0x4510c0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 411) (fun s => s.RIP = (π.pc code 411)) (movR64Imm32Effect (π.pc code 411) 0 0x4510c0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 412) (andR64Imm8Effect (π.pc code 412) 1 0x7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 412) (andR64Imm8Effect (π.pc code 412) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 412) (fun s => s.RIP = (π.pc code 412)) (andR64Imm8Effect (π.pc code 412) 1 0x7) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 135, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 134, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b132 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 408) (cmpMImm8Effect (π.pc code 408) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 408) (ForAllInputs (DataLoadPre (π.pc code 408) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 408) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 408) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 138, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 133, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b131_1 (π : Placement) : Body LinuxUser.KernelData 76 :=
  .letOp (n := 76) (.out (π.pc code 406) (cmpRaxImm32Effect (π.pc code 406) 0x554722) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[74]
    (.letOp (n := 77) (.exec (π.pc code 406) (fun s => s.RIP = (π.pc code 406)) (cmpRaxImm32Effect (π.pc code 406) 0x554722) (Reg.operands [.gpr 0] [])) #v[74]
    (.letOp (n := 78) (.pure (condOp 5)) #v[76]
    (.terminate (.condBr (Fin.last 78) ⟨.local 131, RegMap.args [(0, 74), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (19, 76), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩ ⟨.local 132, RegMap.args [(0, 74), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (19, 76), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩))))

@[cfg_block] noncomputable def b131 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 386) (ForAllInputs (DataStorePre (π.pc code 386) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 386) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 386) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 387) (ForAllInputs (DataStorePre (π.pc code 387) (fun s => AddrMode.addr (.base 0 (.d8 0x1)) s ((π.pc code 387) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 387) (.base 0 (.d8 0x1)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 388) (ForAllInputs (DataStorePre (π.pc code 388) (fun s => AddrMode.addr (.base 0 (.d8 0x2)) s ((π.pc code 388) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 388) (.base 0 (.d8 0x2)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 389) (ForAllInputs (DataStorePre (π.pc code 389) (fun s => AddrMode.addr (.base 0 (.d8 0x3)) s ((π.pc code 389) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 389) (.base 0 (.d8 0x3)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 390) (ForAllInputs (DataStorePre (π.pc code 390) (fun s => AddrMode.addr (.base 0 (.d8 0x4)) s ((π.pc code 390) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 390) (.base 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 391) (ForAllInputs (DataStorePre (π.pc code 391) (fun s => AddrMode.addr (.base 0 (.d8 0x5)) s ((π.pc code 391) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 391) (.base 0 (.d8 0x5)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 392) (ForAllInputs (DataStorePre (π.pc code 392) (fun s => AddrMode.addr (.base 0 (.d8 0x6)) s ((π.pc code 392) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 392) (.base 0 (.d8 0x6)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 393) (ForAllInputs (DataStorePre (π.pc code 393) (fun s => AddrMode.addr (.base 0 (.d8 0x7)) s ((π.pc code 393) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 393) (.base 0 (.d8 0x7)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.exec (π.pc code 394) (ForAllInputs (DataStorePre (π.pc code 394) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 394) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 394) (.base 0 (.d8 0x8)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 64) (.exec (π.pc code 395) (ForAllInputs (DataStorePre (π.pc code 395) (fun s => AddrMode.addr (.base 0 (.d8 0x9)) s ((π.pc code 395) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 395) (.base 0 (.d8 0x9)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 65) (.exec (π.pc code 396) (ForAllInputs (DataStorePre (π.pc code 396) (fun s => AddrMode.addr (.base 0 (.d8 0xa)) s ((π.pc code 396) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 396) (.base 0 (.d8 0xa)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 66) (.exec (π.pc code 397) (ForAllInputs (DataStorePre (π.pc code 397) (fun s => AddrMode.addr (.base 0 (.d8 0xb)) s ((π.pc code 397) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 397) (.base 0 (.d8 0xb)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 67) (.exec (π.pc code 398) (ForAllInputs (DataStorePre (π.pc code 398) (fun s => AddrMode.addr (.base 0 (.d8 0xc)) s ((π.pc code 398) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 398) (.base 0 (.d8 0xc)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 68) (.exec (π.pc code 399) (ForAllInputs (DataStorePre (π.pc code 399) (fun s => AddrMode.addr (.base 0 (.d8 0xd)) s ((π.pc code 399) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 399) (.base 0 (.d8 0xd)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 69) (.exec (π.pc code 400) (ForAllInputs (DataStorePre (π.pc code 400) (fun s => AddrMode.addr (.base 0 (.d8 0xe)) s ((π.pc code 400) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 400) (.base 0 (.d8 0xe)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 70) (.exec (π.pc code 401) (ForAllInputs (DataStorePre (π.pc code 401) (fun s => AddrMode.addr (.base 0 (.d8 0xf)) s ((π.pc code 401) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 401) (.base 0 (.d8 0xf)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 71) (.exec (π.pc code 402) (ForAllInputs (DataStorePre (π.pc code 402) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 402) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 402) (.base 0 (.d8 0x10)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 72) (.exec (π.pc code 403) (ForAllInputs (DataStorePre (π.pc code 403) (fun s => AddrMode.addr (.base 0 (.d8 0x11)) s ((π.pc code 403) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 403) (.base 0 (.d8 0x11)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 73) (.exec (π.pc code 404) (ForAllInputs (DataStorePre (π.pc code 404) (fun s => AddrMode.addr (.base 0 (.d8 0x12)) s ((π.pc code 404) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 404) (.base 0 (.d8 0x12)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 74) (.out (π.pc code 405) (addR64Imm8Effect (π.pc code 405) 0 0x13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 75) (.exec (π.pc code 405) (fun s => s.RIP = (π.pc code 405)) (addR64Imm8Effect (π.pc code 405) 0 0x13) (Reg.operands [.gpr 0] [])) #v[0]
    (b131_1 π)))))))))))))))))))))

@[cfg_block] noncomputable def b130 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 385) (movR64Imm32Effect (π.pc code 385) 0 0x5510e1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 385) (fun s => s.RIP = (π.pc code 385)) (movR64Imm32Effect (π.pc code 385) 0 0x5510e1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 131, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b129 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 383) (cmpR64Imm8Effect (π.pc code 383) 0 0x8) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 383) (fun s => s.RIP = (π.pc code 383)) (cmpR64Imm8Effect (π.pc code 383) 0 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 130, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b128 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 377) (movR32Imm32Effect (π.pc code 377) 5 0 0x8431475a) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 377) (fun s => s.RIP = (π.pc code 377)) (movR32Imm32Effect (π.pc code 377) 5 0 0x8431475a) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 378) (ForAllInputs (DataStorePre (π.pc code 378) (fun s => AddrMode.addr (.rip (π.rel32 code 51)) s ((π.pc code 378) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 378) 0 (.rip (π.rel32 code 51))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 58) (.out (π.pc code 379) (movR64M64Effect (π.pc code 379) 7 (.rip (π.rel32 code 52))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 379) (ForAllInputs (DataLoadPre (π.pc code 379) (fun s => AddrMode.addr (.rip (π.rel32 code 52)) s ((π.pc code 379) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 379) 7 (.rip (π.rel32 code 52))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 380) (movR32Imm32Effect (π.pc code 380) 5 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 380) (fun s => s.RIP = (π.pc code 380)) (movR32Imm32Effect (π.pc code 380) 5 2 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 381) (movR64Imm32Effect (π.pc code 381) 6 0x5510e1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 63) (.exec (π.pc code 381) (fun s => s.RIP = (π.pc code 381)) (movR64Imm32Effect (π.pc code 381) 6 0x5510e1) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.out (π.pc code 382) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 383)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 382) (ForAllInputs (DataPushPre (π.pc code 382))) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 383)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 383⟩) #v[]
    (.terminate (.call ⟨.fn "f_400160", RegMap.args [(0, 55), (1, 1), (2, 60), (3, 3), (4, 64), (5, 5), (6, 62), (7, 58), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 129, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b127 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 366) (ForAllInputs (DataStorePre (π.pc code 366) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 366) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 366) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 367) (ForAllInputs (DataStorePre (π.pc code 367) (fun s => AddrMode.addr (.base 0 (.d8 0x1)) s ((π.pc code 367) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 367) (.base 0 (.d8 0x1)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 368) (ForAllInputs (DataStorePre (π.pc code 368) (fun s => AddrMode.addr (.base 0 (.d8 0x2)) s ((π.pc code 368) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 368) (.base 0 (.d8 0x2)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 369) (ForAllInputs (DataStorePre (π.pc code 369) (fun s => AddrMode.addr (.base 0 (.d8 0x3)) s ((π.pc code 369) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 369) (.base 0 (.d8 0x3)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 370) (ForAllInputs (DataStorePre (π.pc code 370) (fun s => AddrMode.addr (.base 0 (.d8 0x4)) s ((π.pc code 370) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 370) (.base 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 371) (ForAllInputs (DataStorePre (π.pc code 371) (fun s => AddrMode.addr (.base 0 (.d8 0x5)) s ((π.pc code 371) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 371) (.base 0 (.d8 0x5)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 372) (ForAllInputs (DataStorePre (π.pc code 372) (fun s => AddrMode.addr (.base 0 (.d8 0x6)) s ((π.pc code 372) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 372) (.base 0 (.d8 0x6)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 373) (ForAllInputs (DataStorePre (π.pc code 373) (fun s => AddrMode.addr (.base 0 (.d8 0x7)) s ((π.pc code 373) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 373) (.base 0 (.d8 0x7)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 374) (addR64Imm8Effect (π.pc code 374) 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 64) (.exec (π.pc code 374) (fun s => s.RIP = (π.pc code 374)) (addR64Imm8Effect (π.pc code 374) 0 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 65) (.out (π.pc code 375) (cmpR64R64Effect (π.pc code 375) 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[63, 1]
    (.letOp (n := 66) (.exec (π.pc code 375) (fun s => s.RIP = (π.pc code 375)) (cmpR64R64Effect (π.pc code 375) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[63, 1]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 127, RegMap.args [(0, 63), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 128, RegMap.args [(0, 63), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b126 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 365) (leaR64Effect (π.pc code 365) 1 (.base 14 (.d32 0x4510c0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 365) (fun s => s.RIP = (π.pc code 365)) (leaR64Effect (π.pc code 365) 1 (.base 14 (.d32 0x4510c0))) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 127, RegMap.args [(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b125 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 363) (cmpR32Imm8Effect (π.pc code 363) 4 14 0x8) (EffectPart.reads (.flag .CF) [.gpr 14] []) (.flag .CF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 363) (fun s => s.RIP = (π.pc code 363)) (cmpR32Imm8Effect (π.pc code 363) 4 14 0x8) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 128, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 126, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b124 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 359) (ForAllInputs (DataStorePre (π.pc code 359) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 359) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 359) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 360) (incR64Effect (π.pc code 360) 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 360) (fun s => s.RIP = (π.pc code 360)) (incR64Effect (π.pc code 360) 0) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 361) (decR64Effect (π.pc code 361) 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 59) (.out (π.pc code 361) (decR64Effect (π.pc code 361) 1) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 361) (fun s => s.RIP = (π.pc code 361)) (decR64Effect (π.pc code 361) 1) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[1]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 124, RegMap.args [(0, 56), (1, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 125, RegMap.args [(0, 56), (1, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b123 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 355) (movR64R64Effect (π.pc code 355) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 355) (fun s => s.RIP = (π.pc code 355)) (movR64R64Effect (π.pc code 355) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 356) (movR64Imm32Effect (π.pc code 356) 0 0x4510c0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 356) (fun s => s.RIP = (π.pc code 356)) (movR64Imm32Effect (π.pc code 356) 0 0x4510c0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 357) (andR64Imm8Effect (π.pc code 357) 1 0x7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 357) (andR64Imm8Effect (π.pc code 357) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 357) (fun s => s.RIP = (π.pc code 357)) (andR64Imm8Effect (π.pc code 357) 1 0x7) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 125, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 124, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b122 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 353) (cmpMImm8Effect (π.pc code 353) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 353) (ForAllInputs (DataLoadPre (π.pc code 353) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 353) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 353) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 128, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 123, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b121 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 350) (ForAllInputs (DataStorePre (π.pc code 350) (fun s => AddrMode.addr (.rip (π.rel32 code 49)) s ((π.pc code 350) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 350) 0 (.rip (π.rel32 code 49))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 351) (ForAllInputs (DataStorePre (π.pc code 351) (fun s => AddrMode.addr (.rip (π.rel32 code 50)) s ((π.pc code 351) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 351) (.rip (π.rel32 code 50)) 0x2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 130, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b120 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 348) (cmpRaxImm32Effect (π.pc code 348) 0x7fffffff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 348) (cmpRaxImm32Effect (π.pc code 348) 0x7fffffff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 348) (fun s => s.RIP = (π.pc code 348)) (cmpRaxImm32Effect (π.pc code 348) 0x7fffffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 139, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 121, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b119 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 346) (cmpR64Imm8Effect (π.pc code 346) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 346) (fun s => s.RIP = (π.pc code 346)) (cmpR64Imm8Effect (π.pc code 346) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 118, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 120, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b118 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 345) (callEffect (fun _ => (π.sym "f_4003b0")) (π.pc code 346)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 345) (ForAllInputs (DataPushPre (π.pc code 345))) (callEffect (fun _ => (π.sym "f_4003b0")) (π.pc code 346)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 346⟩) #v[]
    (.terminate (.call ⟨.fn "f_4003b0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 119, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b117 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 343) (testR64R64Effect (π.pc code 343) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 343) (fun s => s.RIP = (π.pc code 343)) (testR64R64Effect (π.pc code 343) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 139, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 118, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b116 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 338) (movR64Imm32Effect (π.pc code 338) 7 0x44e040) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 338) (fun s => s.RIP = (π.pc code 338)) (movR64Imm32Effect (π.pc code 338) 7 0x44e040) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 339) (movR64Imm32Effect (π.pc code 339) 6 0x44e008) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 339) (fun s => s.RIP = (π.pc code 339)) (movR64Imm32Effect (π.pc code 339) 6 0x44e008) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 340) (movR32Imm32Effect (π.pc code 340) 5 2 0x4) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 340) (fun s => s.RIP = (π.pc code 340)) (movR32Imm32Effect (π.pc code 340) 5 2 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 341) (movR64R64Effect (π.pc code 341) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 341) (fun s => s.RIP = (π.pc code 341)) (movR64R64Effect (π.pc code 341) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.out (π.pc code 342) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 343)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 342) (ForAllInputs (DataPushPre (π.pc code 342))) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 343)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 343⟩) #v[]
    (.terminate (.call ⟨.fn "f_400014", RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 63), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 117, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b115 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 336) (cmpR32Imm8Effect (π.pc code 336) 4 12 0x4) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 336) (fun s => s.RIP = (π.pc code 336)) (cmpR32Imm8Effect (π.pc code 336) 4 12 0x4) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 128, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 116, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b114 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 333) (incR64Effect (π.pc code 333) 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 333) (fun s => s.RIP = (π.pc code 333)) (incR64Effect (π.pc code 333) 0) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 334) (ForAllInputs (DataStorePre (π.pc code 334) (fun s => AddrMode.addr (.rip (π.rel32 code 46)) s ((π.pc code 334) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 334) 0 (.rip (π.rel32 code 46))) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 130, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b113 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 330) (movR64M64Effect (π.pc code 330) 0 (.rip (π.rel32 code 45))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 330) (ForAllInputs (DataLoadPre (π.pc code 330) (fun s => AddrMode.addr (.rip (π.rel32 code 45)) s ((π.pc code 330) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 330) 0 (.rip (π.rel32 code 45))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 331) (cmpR64Imm8Effect (π.pc code 331) 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 331) (fun s => s.RIP = (π.pc code 331)) (cmpR64Imm8Effect (π.pc code 331) 0 0xff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 114, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b112 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 328) (cmpRaxImm32Effect (π.pc code 328) 0x3641) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 328) (fun s => s.RIP = (π.pc code 328)) (cmpRaxImm32Effect (π.pc code 328) 0x3641) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 113, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b111 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 324) (movR64M64Effect (π.pc code 324) 7 (.rip (π.rel32 code 43))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 324) (ForAllInputs (DataLoadPre (π.pc code 324) (fun s => AddrMode.addr (.rip (π.rel32 code 43)) s ((π.pc code 324) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 324) 7 (.rip (π.rel32 code 43))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 325) (movR32Imm32Effect (π.pc code 325) 5 2 0x3641) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 325) (fun s => s.RIP = (π.pc code 325)) (movR32Imm32Effect (π.pc code 325) 5 2 0x3641) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 326) (movR64Imm32Effect (π.pc code 326) 6 0x5510e1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 326) (fun s => s.RIP = (π.pc code 326)) (movR64Imm32Effect (π.pc code 326) 6 0x5510e1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 327) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 328)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 327) (ForAllInputs (DataPushPre (π.pc code 327))) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 328)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 328⟩) #v[]
    (.terminate (.call ⟨.fn "f_400160", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 61), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 112, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b110 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 322) (testR64R64Effect (π.pc code 322) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 322) (fun s => s.RIP = (π.pc code 322)) (testR64R64Effect (π.pc code 322) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 111, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b109 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 320) (cmpR64Imm8Effect (π.pc code 320) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 320) (fun s => s.RIP = (π.pc code 320)) (cmpR64Imm8Effect (π.pc code 320) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 108, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 110, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b108 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 316) (movR32Imm32Effect (π.pc code 316) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 316) (fun s => s.RIP = (π.pc code 316)) (movR32Imm32Effect (π.pc code 316) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 317) (movR64R64Effect (π.pc code 317) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 317) (fun s => s.RIP = (π.pc code 317)) (movR64R64Effect (π.pc code 317) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 318) (xorR32R32Effect (π.pc code 318) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 318) (fun s => s.RIP = (π.pc code 318)) (xorR32R32Effect (π.pc code 318) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 319) (callEffect (fun _ => (π.sym "f_400330")) (π.pc code 320)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 319) (ForAllInputs (DataPushPre (π.pc code 319))) (callEffect (fun _ => (π.sym "f_400330")) (π.pc code 320)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 320⟩) #v[]
    (.terminate (.call ⟨.fn "f_400330", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 109, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b107 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 311) (movR64M64Effect (π.pc code 311) 0 (.rip (π.rel32 code 40))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 311) (ForAllInputs (DataLoadPre (π.pc code 311) (fun s => AddrMode.addr (.rip (π.rel32 code 40)) s ((π.pc code 311) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 311) 0 (.rip (π.rel32 code 40))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 312) (ForAllInputs (DataStorePre (π.pc code 312) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 312) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 312) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 58) (.out (π.pc code 313) (movR64M64Effect (π.pc code 313) 0 (.rip (π.rel32 code 41))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 313) (ForAllInputs (DataLoadPre (π.pc code 313) (fun s => AddrMode.addr (.rip (π.rel32 code 41)) s ((π.pc code 313) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 313) 0 (.rip (π.rel32 code 41))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 314) (ForAllInputs (DataStorePre (π.pc code 314) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 314) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 314) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[58, 4]
    (.letOp (n := 61) (.out (π.pc code 315) (leaR64Effect (π.pc code 315) 15 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 315) (fun s => s.RIP = (π.pc code 315)) (leaR64Effect (π.pc code 315) 15 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 108, RegMap.args [(0, 58), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b106 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 300) (ForAllInputs (DataStorePre (π.pc code 300) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 300) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 300) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 301) (ForAllInputs (DataStorePre (π.pc code 301) (fun s => AddrMode.addr (.base 0 (.d8 0x1)) s ((π.pc code 301) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 301) (.base 0 (.d8 0x1)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 302) (ForAllInputs (DataStorePre (π.pc code 302) (fun s => AddrMode.addr (.base 0 (.d8 0x2)) s ((π.pc code 302) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 302) (.base 0 (.d8 0x2)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 303) (ForAllInputs (DataStorePre (π.pc code 303) (fun s => AddrMode.addr (.base 0 (.d8 0x3)) s ((π.pc code 303) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 303) (.base 0 (.d8 0x3)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 304) (ForAllInputs (DataStorePre (π.pc code 304) (fun s => AddrMode.addr (.base 0 (.d8 0x4)) s ((π.pc code 304) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 304) (.base 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 305) (ForAllInputs (DataStorePre (π.pc code 305) (fun s => AddrMode.addr (.base 0 (.d8 0x5)) s ((π.pc code 305) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 305) (.base 0 (.d8 0x5)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 306) (ForAllInputs (DataStorePre (π.pc code 306) (fun s => AddrMode.addr (.base 0 (.d8 0x6)) s ((π.pc code 306) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 306) (.base 0 (.d8 0x6)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 307) (ForAllInputs (DataStorePre (π.pc code 307) (fun s => AddrMode.addr (.base 0 (.d8 0x7)) s ((π.pc code 307) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 307) (.base 0 (.d8 0x7)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 308) (addR64Imm8Effect (π.pc code 308) 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 64) (.exec (π.pc code 308) (fun s => s.RIP = (π.pc code 308)) (addR64Imm8Effect (π.pc code 308) 0 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 65) (.out (π.pc code 309) (cmpR64R64Effect (π.pc code 309) 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[63, 1]
    (.letOp (n := 66) (.exec (π.pc code 309) (fun s => s.RIP = (π.pc code 309)) (cmpR64R64Effect (π.pc code 309) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[63, 1]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 106, RegMap.args [(0, 63), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 107, RegMap.args [(0, 63), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b105 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 299) (leaR64Effect (π.pc code 299) 1 (.base 14 (.d32 0x4510c0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 299) (fun s => s.RIP = (π.pc code 299)) (leaR64Effect (π.pc code 299) 1 (.base 14 (.d32 0x4510c0))) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 106, RegMap.args [(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b104 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 297) (cmpR32Imm8Effect (π.pc code 297) 4 14 0x8) (EffectPart.reads (.flag .CF) [.gpr 14] []) (.flag .CF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 297) (fun s => s.RIP = (π.pc code 297)) (cmpR32Imm8Effect (π.pc code 297) 4 14 0x8) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 107, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 105, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b103 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 293) (ForAllInputs (DataStorePre (π.pc code 293) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 293) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 293) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 294) (incR64Effect (π.pc code 294) 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (incR64Effect (π.pc code 294) 0) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 295) (decR64Effect (π.pc code 295) 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 59) (.out (π.pc code 295) (decR64Effect (π.pc code 295) 1) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 295) (fun s => s.RIP = (π.pc code 295)) (decR64Effect (π.pc code 295) 1) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[1]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 103, RegMap.args [(0, 56), (1, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 104, RegMap.args [(0, 56), (1, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b102 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 289) (movR64R64Effect (π.pc code 289) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (movR64R64Effect (π.pc code 289) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 290) (movR64Imm32Effect (π.pc code 290) 0 0x4510c0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 290) (fun s => s.RIP = (π.pc code 290)) (movR64Imm32Effect (π.pc code 290) 0 0x4510c0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 291) (andR64Imm8Effect (π.pc code 291) 1 0x7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 291) (andR64Imm8Effect (π.pc code 291) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (andR64Imm8Effect (π.pc code 291) 1 0x7) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 104, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 103, RegMap.args [(0, 57), (1, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b101 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 287) (cmpMImm8Effect (π.pc code 287) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 287) (ForAllInputs (DataLoadPre (π.pc code 287) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 287) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 287) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 107, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 102, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b100 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 285) (testR64R64Effect (π.pc code 285) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 285) (fun s => s.RIP = (π.pc code 285)) (testR64R64Effect (π.pc code 285) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 101, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b99 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 280) (movR64Imm32Effect (π.pc code 280) 7 0x44e040) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 280) (fun s => s.RIP = (π.pc code 280)) (movR64Imm32Effect (π.pc code 280) 7 0x44e040) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 281) (movR64Imm32Effect (π.pc code 281) 6 0x44e008) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 281) (fun s => s.RIP = (π.pc code 281)) (movR64Imm32Effect (π.pc code 281) 6 0x44e008) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 282) (movR32Imm32Effect (π.pc code 282) 5 2 0x82) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 282) (fun s => s.RIP = (π.pc code 282)) (movR32Imm32Effect (π.pc code 282) 5 2 0x82) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 283) (xorR32R32Effect (π.pc code 283) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 283) (fun s => s.RIP = (π.pc code 283)) (xorR32R32Effect (π.pc code 283) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 284) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 285)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 284) (ForAllInputs (DataPushPre (π.pc code 284))) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 285)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 285⟩) #v[]
    (.terminate (.call ⟨.fn "f_400014", RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 63), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 100, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b98 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 278) (cmpR32Imm8Effect (π.pc code 278) 4 12 0x6) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 278) (fun s => s.RIP = (π.pc code 278)) (cmpR32Imm8Effect (π.pc code 278) 4 12 0x6) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 99, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b97 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 276) (testR64R64Effect (π.pc code 276) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 276) (fun s => s.RIP = (π.pc code 276)) (testR64R64Effect (π.pc code 276) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 122, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 98, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b96 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 271) (movR64Imm32Effect (π.pc code 271) 7 0x44e040) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 271) (fun s => s.RIP = (π.pc code 271)) (movR64Imm32Effect (π.pc code 271) 7 0x44e040) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 272) (movR64Imm32Effect (π.pc code 272) 6 0x44e008) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 272) (fun s => s.RIP = (π.pc code 272)) (movR64Imm32Effect (π.pc code 272) 6 0x44e008) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 273) (movR32R32Effect (π.pc code 273) 3 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (movR32R32Effect (π.pc code 273) 3 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 274) (movR64R64Effect (π.pc code 274) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 274) (fun s => s.RIP = (π.pc code 274)) (movR64R64Effect (π.pc code 274) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.out (π.pc code 275) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 276)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 275) (ForAllInputs (DataPushPre (π.pc code 275))) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 276)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 276⟩) #v[]
    (.terminate (.call ⟨.fn "f_400014", RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 63), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 97, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b95 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 267) (movR32R32Effect (π.pc code 267) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (movR32R32Effect (π.pc code 267) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 268) (orR32Imm8Effect (π.pc code 268) 3 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 268) (fun s => s.RIP = (π.pc code 268)) (orR32Imm8Effect (π.pc code 268) 3 0 0x4) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 269) (cmpR32Imm8Effect (π.pc code 269) 3 0 0x6) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 269) (fun s => s.RIP = (π.pc code 269)) (cmpR32Imm8Effect (π.pc code 269) 3 0 0x6) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 128, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 96, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b94 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 94)) 55⟩)

@[cfg_block] noncomputable def b93 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 264) (cmpR64Imm8Effect (π.pc code 264) 0 0x1d) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (cmpR64Imm8Effect (π.pc code 264) 0 0x1d) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 130, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 94, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b92 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 260) (movR64M64Effect (π.pc code 260) 7 (.rip (π.rel32 code 36))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 260) (ForAllInputs (DataLoadPre (π.pc code 260) (fun s => AddrMode.addr (.rip (π.rel32 code 36)) s ((π.pc code 260) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 260) 7 (.rip (π.rel32 code 36))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 261) (movR32Imm32Effect (π.pc code 261) 5 2 0x1d) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 261) (fun s => s.RIP = (π.pc code 261)) (movR32Imm32Effect (π.pc code 261) 5 2 0x1d) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 262) (movR64Imm32Effect (π.pc code 262) 6 0x5510e1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (movR64Imm32Effect (π.pc code 262) 6 0x5510e1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 263) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 264)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 263) (ForAllInputs (DataPushPre (π.pc code 263))) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 264)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 264⟩) #v[]
    (.terminate (.call ⟨.fn "f_400160", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 61), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 93, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b91 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 258) (testR64R64Effect (π.pc code 258) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 258) (fun s => s.RIP = (π.pc code 258)) (testR64R64Effect (π.pc code 258) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 92, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b90 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 253) (movR64Imm32Effect (π.pc code 253) 7 0x44e040) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 253) (fun s => s.RIP = (π.pc code 253)) (movR64Imm32Effect (π.pc code 253) 7 0x44e040) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 254) (movR64Imm32Effect (π.pc code 254) 6 0x44e008) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 254) (fun s => s.RIP = (π.pc code 254)) (movR64Imm32Effect (π.pc code 254) 6 0x44e008) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 255) (movR32Imm32Effect (π.pc code 255) 5 2 0x85) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 255) (fun s => s.RIP = (π.pc code 255)) (movR32Imm32Effect (π.pc code 255) 5 2 0x85) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 256) (xorR32R32Effect (π.pc code 256) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 256) (fun s => s.RIP = (π.pc code 256)) (xorR32R32Effect (π.pc code 256) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 257) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 258)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 257) (ForAllInputs (DataPushPre (π.pc code 257))) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 258)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 258⟩) #v[]
    (.terminate (.call ⟨.fn "f_400014", RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 63), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 91, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b89 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 251) (cmpM8Imm8Effect (π.pc code 251) 7 (.rip (π.rel32 code 34)) 0x3) (EffectPart.reads (.flag .ZF) [] []) (.flag .ZF)) #v[]
    (.letOp (n := 56) (.exec (π.pc code 251) (ForAllInputs (DataLoadPre (π.pc code 251) (fun s => AddrMode.addr (.rip (π.rel32 code 34)) s ((π.pc code 251) + BitVec.ofNat 64 7)) 1)) (cmpM8Imm8Effect (π.pc code 251) 7 (.rip (π.rel32 code 34)) 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 130, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 90, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b88 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 249) (testR64R64Effect (π.pc code 249) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 249) (fun s => s.RIP = (π.pc code 249)) (testR64R64Effect (π.pc code 249) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 139, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 89, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b87 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 238) (ForAllInputs (DataStorePre (π.pc code 238) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 238) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 238) (.base 1 .none) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 239) (ForAllInputs (DataStorePre (π.pc code 239) (fun s => AddrMode.addr (.base 1 (.d8 0x1)) s ((π.pc code 239) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 239) (.base 1 (.d8 0x1)) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 240) (ForAllInputs (DataStorePre (π.pc code 240) (fun s => AddrMode.addr (.base 1 (.d8 0x2)) s ((π.pc code 240) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 240) (.base 1 (.d8 0x2)) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 241) (ForAllInputs (DataStorePre (π.pc code 241) (fun s => AddrMode.addr (.base 1 (.d8 0x3)) s ((π.pc code 241) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 241) (.base 1 (.d8 0x3)) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.exec (π.pc code 242) (ForAllInputs (DataStorePre (π.pc code 242) (fun s => AddrMode.addr (.base 1 (.d8 0x4)) s ((π.pc code 242) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 242) (.base 1 (.d8 0x4)) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 243) (ForAllInputs (DataStorePre (π.pc code 243) (fun s => AddrMode.addr (.base 1 (.d8 0x5)) s ((π.pc code 243) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 243) (.base 1 (.d8 0x5)) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 61) (.exec (π.pc code 244) (ForAllInputs (DataStorePre (π.pc code 244) (fun s => AddrMode.addr (.base 1 (.d8 0x6)) s ((π.pc code 244) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 244) (.base 1 (.d8 0x6)) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 245) (ForAllInputs (DataStorePre (π.pc code 245) (fun s => AddrMode.addr (.base 1 (.d8 0x7)) s ((π.pc code 245) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 245) (.base 1 (.d8 0x7)) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 63) (.out (π.pc code 246) (addR64Imm8Effect (π.pc code 246) 1 0x8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 64) (.exec (π.pc code 246) (fun s => s.RIP = (π.pc code 246)) (addR64Imm8Effect (π.pc code 246) 1 0x8) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 65) (.out (π.pc code 247) (cmpR64R64Effect (π.pc code 247) 1 2) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 2] []) (.flag .ZF)) #v[63, 2]
    (.letOp (n := 66) (.exec (π.pc code 247) (fun s => s.RIP = (π.pc code 247)) (cmpR64R64Effect (π.pc code 247) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[63, 2]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 87, RegMap.args [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 88, RegMap.args [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b86 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 237) (leaR64Effect (π.pc code 237) 2 (.base 14 (.d32 0x4510c0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (leaR64Effect (π.pc code 237) 2 (.base 14 (.d32 0x4510c0))) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 87, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b85 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 235) (cmpR32Imm8Effect (π.pc code 235) 4 14 0x8) (EffectPart.reads (.flag .CF) [.gpr 14] []) (.flag .CF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 235) (fun s => s.RIP = (π.pc code 235)) (cmpR32Imm8Effect (π.pc code 235) 4 14 0x8) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 88, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 86, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b84 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 231) (ForAllInputs (DataStorePre (π.pc code 231) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 231) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 231) (.base 1 .none) 0x0) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 56) (.out (π.pc code 232) (incR64Effect (π.pc code 232) 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 232) (fun s => s.RIP = (π.pc code 232)) (incR64Effect (π.pc code 232) 1) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[1]
    (.letOp (n := 58) (.out (π.pc code 233) (decR64Effect (π.pc code 233) 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.out (π.pc code 233) (decR64Effect (π.pc code 233) 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .ZF)) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 233) (fun s => s.RIP = (π.pc code 233)) (decR64Effect (π.pc code 233) 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 84, RegMap.args [(0, 0), (1, 56), (2, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 85, RegMap.args [(0, 0), (1, 56), (2, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b83 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 227) (movR64R64Effect (π.pc code 227) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 227) (fun s => s.RIP = (π.pc code 227)) (movR64R64Effect (π.pc code 227) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 228) (movR64Imm32Effect (π.pc code 228) 1 0x4510c0) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 228) (fun s => s.RIP = (π.pc code 228)) (movR64Imm32Effect (π.pc code 228) 1 0x4510c0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 229) (andR64Imm8Effect (π.pc code 229) 2 0x7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 229) (andR64Imm8Effect (π.pc code 229) 2 0x7) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 229) (fun s => s.RIP = (π.pc code 229)) (andR64Imm8Effect (π.pc code 229) 2 0x7) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 85, RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 84, RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b82 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 225) (cmpMImm8Effect (π.pc code 225) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 225) (ForAllInputs (DataLoadPre (π.pc code 225) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 225) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 225) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 88, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 83, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b81 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 220) (movR64Imm32Effect (π.pc code 220) 7 0x44e040) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 220) (fun s => s.RIP = (π.pc code 220)) (movR64Imm32Effect (π.pc code 220) 7 0x44e040) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 221) (movR64Imm32Effect (π.pc code 221) 6 0x44e008) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (movR64Imm32Effect (π.pc code 221) 6 0x44e008) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 222) (movR32Imm32Effect (π.pc code 222) 5 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 222) (fun s => s.RIP = (π.pc code 222)) (movR32Imm32Effect (π.pc code 222) 5 2 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 223) (movR64R64Effect (π.pc code 223) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 223) (fun s => s.RIP = (π.pc code 223)) (movR64R64Effect (π.pc code 223) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.out (π.pc code 224) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 225)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 224) (ForAllInputs (DataPushPre (π.pc code 224))) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 225)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 225⟩) #v[]
    (.terminate (.call ⟨.fn "f_400014", RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 63), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 82, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b80 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 218) (cmpR32Imm8Effect (π.pc code 218) 4 12 0x3) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 218) (fun s => s.RIP = (π.pc code 218)) (cmpR32Imm8Effect (π.pc code 218) 4 12 0x3) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 128, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 81, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b79 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 79)) 55⟩)

@[cfg_block] noncomputable def b78 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 215) (cmpR64R64Effect (π.pc code 215) 0 15) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[0, 15]
    (.letOp (n := 56) (.exec (π.pc code 215) (fun s => s.RIP = (π.pc code 215)) (cmpR64R64Effect (π.pc code 215) 0 15) (Reg.operands [.gpr 0, .gpr 15] [])) #v[0, 15]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 130, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 79, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b77 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 211) (movR64M64Effect (π.pc code 211) 7 (.rip (π.rel32 code 31))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 211) (ForAllInputs (DataLoadPre (π.pc code 211) (fun s => AddrMode.addr (.rip (π.rel32 code 31)) s ((π.pc code 211) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 211) 7 (.rip (π.rel32 code 31))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 212) (movR64Imm32Effect (π.pc code 212) 6 0x5510e1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (movR64Imm32Effect (π.pc code 212) 6 0x5510e1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 213) (movR64R64Effect (π.pc code 213) 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 213) (fun s => s.RIP = (π.pc code 213)) (movR64R64Effect (π.pc code 213) 2 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 214) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 215)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 214) (ForAllInputs (DataPushPre (π.pc code 214))) (callEffect (fun _ => (π.sym "f_400160")) (π.pc code 215)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 215⟩) #v[]
    (.terminate (.call ⟨.fn "f_400160", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 78, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b76 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 204) (ForAllInputs (DataStorePre (π.pc code 204) (fun s => AddrMode.addr (.rip (π.rel32 code 29)) s ((π.pc code 204) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 204) 10 (.rip (π.rel32 code 29)) 0x8131475a) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.out (π.pc code 205) (movR32R32Effect (π.pc code 205) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (movR32R32Effect (π.pc code 205) 2 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 206) (bswapR32Effect (π.pc code 206) 2 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[56]
    (.letOp (n := 59) (.exec (π.pc code 206) (fun s => s.RIP = (π.pc code 206)) (bswapR32Effect (π.pc code 206) 2 1) (Reg.operands [.gpr 1] [])) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 207) (ForAllInputs (DataStorePre (π.pc code 207) (fun s => AddrMode.addr (.rip (π.rel32 code 30)) s ((π.pc code 207) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 207) 1 (.rip (π.rel32 code 30))) (Reg.operands [.gpr 1] [])) #v[58]
    (.letOp (n := 61) (.out (π.pc code 208) (leaR64Effect (π.pc code 208) 15 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (leaR64Effect (π.pc code 208) 15 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 209) (cmpRaxImm32Effect (π.pc code 209) 0x363a) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 64) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (cmpRaxImm32Effect (π.pc code 209) 0x363a) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 65) (.pure (condOp 3)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 142, RegMap.args [(0, 0), (1, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 77, RegMap.args [(0, 0), (1, 58), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b75 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 202) (testR64R64Effect (π.pc code 202) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (testR64R64Effect (π.pc code 202) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 76, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b74 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 197) (movR64Imm32Effect (π.pc code 197) 7 0x44e040) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (movR64Imm32Effect (π.pc code 197) 7 0x44e040) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 198) (movR64Imm32Effect (π.pc code 198) 6 0x44e008) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (movR64Imm32Effect (π.pc code 198) 6 0x44e008) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 199) (movR32Imm32Effect (π.pc code 199) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (movR32Imm32Effect (π.pc code 199) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 200) (movR64R64Effect (π.pc code 200) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (movR64R64Effect (π.pc code 200) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.out (π.pc code 201) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 202)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 201) (ForAllInputs (DataPushPre (π.pc code 201))) (callEffect (fun _ => (π.sym "f_400014")) (π.pc code 202)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 202⟩) #v[]
    (.terminate (.call ⟨.fn "f_400014", RegMap.args [(0, 0), (1, 61), (2, 59), (3, 3), (4, 63), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 75, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b73 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 195) (cmpR32Imm8Effect (π.pc code 195) 4 12 0x1) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (cmpR32Imm8Effect (π.pc code 195) 4 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 128, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 74, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b72 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 194) (jmpM64Effect (π.pc code 194) 7 (.abs (some 0) 3 0x407058)) (EffectPart.reads (.target) [.gpr 0] []) (.target)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 194) (ForAllInputs (DataJmpMemPre (π.pc code 194) 7 (.abs (some 0) 3 0x407058))) (jmpM64Effect (π.pc code 194) 7 (.abs (some 0) 3 0x407058)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.switchBr ⟨55, by decide⟩ (VM.tableEdges π code [73, 115, 80, 95] (RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57)))))

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 191) (movzxR32M8Effect (π.pc code 191) 7 0 (.rip (π.rel32 code 27))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 191) (ForAllInputs (DataLoadPre (π.pc code 191) (fun s => AddrMode.addr (.rip (π.rel32 code 27)) s ((π.pc code 191) + BitVec.ofNat 64 7)) 1)) (movzxR32M8Effect (π.pc code 191) 7 0 (.rip (π.rel32 code 27))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 192) (cmpR64Imm8Effect (π.pc code 192) 0 0x3) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 192) (cmpR64Imm8Effect (π.pc code 192) 0 0x3) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (cmpR64Imm8Effect (π.pc code 192) 0 0x3) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 128, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 72, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 188) (addR64R64Effect (π.pc code 188) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (addR64R64Effect (π.pc code 188) 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.letOp (n := 57) (.out (π.pc code 189) (subR64R64Effect (π.pc code 189) 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 0] []) (.reg (.gpr 15))) #v[15, 0]
    (.letOp (n := 58) (.out (π.pc code 189) (subR64R64Effect (π.pc code 189) 15 0) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 0] []) (.flag .ZF)) #v[15, 0]
    (.letOp (n := 59) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (subR64R64Effect (π.pc code 189) 15 0) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 0]
    (.letOp (n := 60) (.pure (condOp 5)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 66, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 71, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 186) (cmpR64R64Effect (π.pc code 186) 15 0) (EffectPart.reads (.flag .CF) [.gpr 15, .gpr 0] []) (.flag .CF)) #v[15, 0]
    (.letOp (n := 56) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (cmpR64R64Effect (π.pc code 186) 15 0) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 0]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b68 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 184) (testR64R64Effect (π.pc code 184) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 184) (testR64R64Effect (π.pc code 184) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 184) (testR64R64Effect (π.pc code 184) 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 184) (fun s => s.RIP = (π.pc code 184)) (testR64R64Effect (π.pc code 184) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 69, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 182) (cmpR64Imm8Effect (π.pc code 182) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (cmpR64Imm8Effect (π.pc code 182) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 66, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 68, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 178) (movR64R64Effect (π.pc code 178) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (movR64R64Effect (π.pc code 178) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 179) (movR64R64Effect (π.pc code 179) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (movR64R64Effect (π.pc code 179) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 180) (movR64R64Effect (π.pc code 180) 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (movR64R64Effect (π.pc code 180) 2 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 181) (callEffect (fun _ => (π.sym "f_4000c0")) (π.pc code 182)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 181) (ForAllInputs (DataPushPre (π.pc code 181))) (callEffect (fun _ => (π.sym "f_4000c0")) (π.pc code 182)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 182⟩) #v[]
    (.terminate (.call ⟨.fn "f_4000c0", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 67, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 175) (movR64M64Effect (π.pc code 175) 13 (.rip (π.rel32 code 25))) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 175) (ForAllInputs (DataLoadPre (π.pc code 175) (fun s => AddrMode.addr (.rip (π.rel32 code 25)) s ((π.pc code 175) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 175) 13 (.rip (π.rel32 code 25))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 176) (movR64Imm32Effect (π.pc code 176) 5 0x4510c0) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (movR64Imm32Effect (π.pc code 176) 5 0x4510c0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 177) (movR64R64Effect (π.pc code 177) 15 14) (EffectPart.reads (.reg (.gpr 15)) [.gpr 14] []) (.reg (.gpr 15))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (movR64R64Effect (π.pc code 177) 15 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 66, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 57), (8, 8), (9, 9), (12, 12), (13, 55), (14, 14), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 173) (cmpMImm8Effect (π.pc code 173) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 173) (ForAllInputs (DataLoadPre (π.pc code 173) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 173) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 173) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 71, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 65, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 171) (cmpR32Imm32Effect (π.pc code 171) 7 14 0x100011) (EffectPart.reads (.flag .CF) [.gpr 14] []) (.flag .CF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (cmpR32Imm32Effect (π.pc code 171) 7 14 0x100011) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 141, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 64, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 169) (cmpMImm32Effect (π.pc code 169) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x10001000) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 169) (ForAllInputs (DataLoadPre (π.pc code 169) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 169) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 169) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x10001000) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 167) (cmpMImm32Effect (π.pc code 167) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x10410a00) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 167) (ForAllInputs (DataLoadPre (π.pc code 167) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 167) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 167) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x10410a00) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 62, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b60 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 60)) 55⟩)

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 164) (cmpMImm8Effect (π.pc code 164) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 164) (ForAllInputs (DataLoadPre (π.pc code 164) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 164) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 164) 5 32 (.sib 4 none 0 (.d8 0x4)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 60, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b58 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 58)) 55⟩)

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 161) (cmpMImm32Effect (π.pc code 161) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x15000000) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 161) (ForAllInputs (DataLoadPre (π.pc code 161) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 161) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 161) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x15000000) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b56 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 56)) 55⟩)

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 158) (cmpMImm32Effect (π.pc code 158) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x39360000) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 158) (ForAllInputs (DataLoadPre (π.pc code 158) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 158) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 158) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x39360000) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 56, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b54 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 54)) 55⟩)

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 155) (cmpMImm32Effect (π.pc code 155) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x61000000) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 155) (ForAllInputs (DataLoadPre (π.pc code 155) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 155) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 155) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x61000000) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 54, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b52 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 52)) 55⟩)

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 148) (cmpMImm32Effect (π.pc code 148) 10 32 (.rip (π.rel32 code 24)) 0x1aac) (EffectPart.reads (.flag .ZF) [] []) (.flag .ZF)) #v[]
    (.letOp (n := 56) (.exec (π.pc code 148) (ForAllInputs (DataLoadPre (π.pc code 148) (fun s => AddrMode.addr (.rip (π.rel32 code 24)) s ((π.pc code 148) + BitVec.ofNat 64 10)) 4)) (cmpMImm32Effect (π.pc code 148) 10 32 (.rip (π.rel32 code 24)) 0x1aac) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 149) (movR32Imm32Effect (π.pc code 149) 5 0 0x100010) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (movR32Imm32Effect (π.pc code 149) 5 0 0x100010) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 150) (movR32Imm32Effect (π.pc code 150) 5 1 0xa4110) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (movR32Imm32Effect (π.pc code 150) 5 1 0xa4110) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 151) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 151) 4 0 1)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[57, 59, 55]
    (.letOp (n := 62) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 151) 4 0 1)) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[57, 59, 55]
    (.letOp (n := 63) (.out (π.pc code 152) (cmpR32R32Effect (π.pc code 152) 3 0 14) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 14] []) (.flag .ZF)) #v[61, 14]
    (.letOp (n := 64) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (cmpR32R32Effect (π.pc code 152) 3 0 14) (Reg.operands [.gpr 0, .gpr 14] [])) #v[61, 14]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 63, RegMap.args [(0, 61), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 52, RegMap.args [(0, 61), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 146) (cmpM8Imm8Effect (π.pc code 146) 7 (.rip (π.rel32 code 23)) 0x2) (EffectPart.reads (.flag .ZF) [] []) (.flag .ZF)) #v[]
    (.letOp (n := 56) (.exec (π.pc code 146) (ForAllInputs (DataLoadPre (π.pc code 146) (fun s => AddrMode.addr (.rip (π.rel32 code 23)) s ((π.pc code 146) + BitVec.ofNat 64 7)) 1)) (cmpM8Imm8Effect (π.pc code 146) 7 (.rip (π.rel32 code 23)) 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 61, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 51, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b49 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 49)) 55⟩)

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 143) (cmpMImm32Effect (π.pc code 143) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x18040000) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 143) (ForAllInputs (DataLoadPre (π.pc code 143) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 143) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 143) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x18040000) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 49, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b47 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 47)) 55⟩)

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 140) (cmpMImm32Effect (π.pc code 140) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x1b000000) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 140) (ForAllInputs (DataLoadPre (π.pc code 140) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 140) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 140) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x1b000000) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 47, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b45 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 45)) 55⟩)

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 137) (cmpR32Imm32Effect (π.pc code 137) 7 14 0x3001) (EffectPart.reads (.flag .CF) [.gpr 14] []) (.flag .CF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (cmpR32Imm32Effect (π.pc code 137) 7 14 0x3001) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 64, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 136) (jmpM64Effect (π.pc code 136) 7 (.abs (some 0) 3 0x407030)) (EffectPart.reads (.target) [.gpr 0] []) (.target)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 136) (ForAllInputs (DataJmpMemPre (π.pc code 136) 7 (.abs (some 0) 3 0x407030))) (jmpM64Effect (π.pc code 136) 7 (.abs (some 0) 3 0x407030)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.switchBr ⟨55, by decide⟩ (VM.tableEdges π code [44, 55, 4, 59, 57] (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57)))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 133) (leaR32Effect (π.pc code 133) 8 0 (.sib 12 none 0 (.d32 0xffffff7f))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (leaR32Effect (π.pc code 133) 8 0 (.sib 12 none 0 (.d32 0xffffff7f))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 134) (cmpR32Imm8Effect (π.pc code 134) 3 0 0x4) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 134) (cmpR32Imm8Effect (π.pc code 134) 3 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (cmpR32Imm8Effect (π.pc code 134) 3 0 0x4) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 43, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b41 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 41)) 55⟩)

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 130) (cmpMImm32Effect (π.pc code 130) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x20000000) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 130) (ForAllInputs (DataLoadPre (π.pc code 130) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 130) + BitVec.ofNat 64 8)) 4)) (cmpMImm32Effect (π.pc code 130) 8 32 (.sib 4 none 0 (.d8 0x4)) 0x20000000) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 129) (jmpM64Effect (π.pc code 129) 7 (.abs (some 0) 3 0x407000)) (EffectPart.reads (.target) [.gpr 0] []) (.target)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 129) (ForAllInputs (DataJmpMemPre (π.pc code 129) 7 (.abs (some 0) 3 0x407000))) (jmpM64Effect (π.pc code 129) 7 (.abs (some 0) 3 0x407000)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.switchBr ⟨55, by decide⟩ (VM.tableEdges π code [40, 48, 50, 53, 4, 46] (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57)))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 121) (movR32M32LowEffect (π.pc code 121) 0 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 121) (ForAllInputs (DataLoadPre (π.pc code 121) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 121) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 121) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 122) (ForAllInputs (DataStorePre (π.pc code 122) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 122) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 122) 0 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 58) (.out (π.pc code 123) (movR32R32Effect (π.pc code 123) 3 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (movR32R32Effect (π.pc code 123) 3 14 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 124) (bswapR32Effect (π.pc code 124) 3 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (bswapR32Effect (π.pc code 124) 3 14) (Reg.operands [.gpr 14] [])) #v[58]
    (.letOp (n := 62) (.out (π.pc code 125) (movzxR32M8Effect (π.pc code 125) 6 12 (.sib 4 none 0 (.d8 0xb))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 125) (ForAllInputs (DataLoadPre (π.pc code 125) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xb)) s ((π.pc code 125) + BitVec.ofNat 64 6)) 1)) (movzxR32M8Effect (π.pc code 125) 6 12 (.sib 4 none 0 (.d8 0xb))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 126) (leaR32Effect (π.pc code 126) 5 0 (.sib 12 none 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (leaR32Effect (π.pc code 126) 5 0 (.sib 12 none 0 (.d8 0xff))) (Reg.operands [.gpr 12] [])) #v[62]
    (.letOp (n := 66) (.out (π.pc code 127) (cmpR32Imm8Effect (π.pc code 127) 3 0 0x5) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[64]
    (.letOp (n := 67) (.out (π.pc code 127) (cmpR32Imm8Effect (π.pc code 127) 3 0 0x5) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (cmpR32Imm8Effect (π.pc code 127) 3 0 0x5) (Reg.operands [.gpr 0] [])) #v[64]
    (.letOp (n := 69) (.pure (condOp 7)) #v[66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 42, RegMap.args [(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 62), (13, 13), (14, 60), (15, 15), (16, 66), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 39, RegMap.args [(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 62), (13, 13), (14, 60), (15, 15), (16, 66), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 115) (movzxR32M8Effect (π.pc code 115) 5 0 (.sib 4 none 0 (.d8 0xa))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 115) (ForAllInputs (DataLoadPre (π.pc code 115) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xa)) s ((π.pc code 115) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 115) 5 0 (.sib 4 none 0 (.d8 0xa))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 116) (shlR32Effect (π.pc code 116) 3 0 16) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (shlR32Effect (π.pc code 116) 3 0 16) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 117) (movzxR32M16Effect (π.pc code 117) 5 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 117) (ForAllInputs (DataLoadPre (π.pc code 117) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 117) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 117) 5 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 118) (orR32R32Effect (π.pc code 118) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (orR32R32Effect (π.pc code 118) 2 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 119) (cmpR32Imm32Effect (π.pc code 119) 6 1 0x31475a) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (cmpR32Imm32Effect (π.pc code 119) 6 1 0x31475a) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 4, RegMap.args [(0, 57), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 38, RegMap.args [(0, 57), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 112) (addR64R64Effect (π.pc code 112) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0] []) (.reg (.gpr 12))) #v[12, 0]
    (.letOp (n := 56) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (addR64R64Effect (π.pc code 112) 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 0]
    (.letOp (n := 57) (.out (π.pc code 113) (subR64R64Effect (π.pc code 113) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 0]
    (.letOp (n := 58) (.out (π.pc code 113) (subR64R64Effect (π.pc code 113) 13 0) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 0] []) (.flag .ZF)) #v[13, 0]
    (.letOp (n := 59) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (subR64R64Effect (π.pc code 113) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 0]
    (.letOp (n := 60) (.pure (condOp 5)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 57), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 57), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 110) (cmpR64R64Effect (π.pc code 110) 13 0) (EffectPart.reads (.flag .CF) [.gpr 13, .gpr 0] []) (.flag .CF)) #v[13, 0]
    (.letOp (n := 56) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (cmpR64R64Effect (π.pc code 110) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 0]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 36, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (testR64R64Effect (π.pc code 108) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 108) (testR64R64Effect (π.pc code 108) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 108) (testR64R64Effect (π.pc code 108) 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (testR64R64Effect (π.pc code 108) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (cmpR64Imm8Effect (π.pc code 106) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (cmpR64Imm8Effect (π.pc code 106) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR64R64Effect (π.pc code 102) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (movR64R64Effect (π.pc code 102) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 103) (movR64R64Effect (π.pc code 103) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movR64R64Effect (π.pc code 103) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 104) (movR64R64Effect (π.pc code 104) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (movR64R64Effect (π.pc code 104) 2 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 105) (callEffect (fun _ => (π.sym "f_4000c0")) (π.pc code 106)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 105) (ForAllInputs (DataPushPre (π.pc code 105))) (callEffect (fun _ => (π.sym "f_4000c0")) (π.pc code 106)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 106⟩) #v[]
    (.terminate (.call ⟨.fn "f_4000c0", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 33, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 98) (ForAllInputs (DataStorePre (π.pc code 98) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 98) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 98) (.sib 4 none 0 (.d8 0x8)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 99) (movR64R64Effect (π.pc code 99) 12 3) (EffectPart.reads (.reg (.gpr 12)) [.gpr 3] []) (.reg (.gpr 12))) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (movR64R64Effect (π.pc code 99) 12 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.out (π.pc code 100) (movR32Imm32Effect (π.pc code 100) 6 13 0x8) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movR32Imm32Effect (π.pc code 100) 6 13 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (fun _ => nopEffect (π.pc code 101) 1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 56), (13, 58), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (movR64R64Effect (π.pc code 84) 15 2) (EffectPart.reads (.reg (.gpr 15)) [.gpr 2] []) (.reg (.gpr 15))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR64R64Effect (π.pc code 84) 15 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 85) (ForAllInputs (DataStorePre (π.pc code 85) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 85) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 85) 14 (.rip (π.rel32 code 9))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 86) (ForAllInputs (DataStorePre (π.pc code 86) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 86) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 86) 2 (.rip (π.rel32 code 10))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 87) (ForAllInputs (DataStorePre (π.pc code 87) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 87) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 87) (.rip (π.rel32 code 11)) 0x407105) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 88) (ForAllInputs (DataStorePre (π.pc code 88) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 88) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 88) (.rip (π.rel32 code 12)) 0xfffe) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 89) (ForAllInputs (DataStorePre (π.pc code 89) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 89) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 89) (.rip (π.rel32 code 13)) 0xfffe) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.exec (π.pc code 90) (ForAllInputs (DataStorePre (π.pc code 90) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 90) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 90) (.rip (π.rel32 code 14)) 0x79ff4) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 91) (ForAllInputs (DataStorePre (π.pc code 91) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 91) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 91) (.rip (π.rel32 code 15)) 0x7a1e8) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.exec (π.pc code 92) (ForAllInputs (DataStorePre (π.pc code 92) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 92) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 92) 10 (.rip (π.rel32 code 16)) 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.exec (π.pc code 93) (ForAllInputs (DataStorePre (π.pc code 93) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 93) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 93) (.rip (π.rel32 code 17)) 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 94) (ForAllInputs (DataStorePre (π.pc code 94) (fun s => AddrMode.addr (.rip (π.rel32 code 18)) s ((π.pc code 94) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 94) (.rip (π.rel32 code 18)) 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.exec (π.pc code 95) (ForAllInputs (DataStorePre (π.pc code 95) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 95) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 95) (.rip (π.rel32 code 19)) 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.exec (π.pc code 96) (ForAllInputs (DataStorePre (π.pc code 96) (fun s => AddrMode.addr (.rip (π.rel32 code 20)) s ((π.pc code 96) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 96) (.rip (π.rel32 code 20)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 97) (ForAllInputs (DataStorePre (π.pc code 97) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 97) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 97) (.rip (π.rel32 code 21)) 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (cmpR64Imm8Effect (π.pc code 82) 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (cmpR64Imm8Effect (π.pc code 82) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 80) (movR32Imm32Effect (π.pc code 80) 5 7 0x1388) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (movR32Imm32Effect (π.pc code 80) 5 7 0x1388) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 81) (callEffect (fun _ => (π.sym "f_400510")) (π.pc code 82)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 81) (ForAllInputs (DataPushPre (π.pc code 81))) (callEffect (fun _ => (π.sym "f_400510")) (π.pc code 82)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 82⟩) #v[]
    (.terminate (.call ⟨.fn "f_400510", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 29, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 78) (testR8R8Effect (π.pc code 78) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (testR8R8Effect (π.pc code 78) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (movR64R64Effect (π.pc code 76) 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movR64R64Effect (π.pc code 76) 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 77) (callEffect (fun _ => (π.sym "f_400560")) (π.pc code 78)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 77) (ForAllInputs (DataPushPre (π.pc code 77))) (callEffect (fun _ => (π.sym "f_400560")) (π.pc code 78)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 78⟩) #v[]
    (.terminate (.call ⟨.fn "f_400560", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 27, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (testAlImm8Effect (π.pc code 74) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (testAlImm8Effect (π.pc code 74) 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 71) (movR64R64Effect (π.pc code 71) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0] []) (.reg (.gpr 14))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (movR64R64Effect (π.pc code 71) 14 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 72) (movR32Imm32Effect (π.pc code 72) 5 7 0x2328) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movR32Imm32Effect (π.pc code 72) 5 7 0x2328) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 73) (callEffect (fun _ => (π.sym "f_400510")) (π.pc code 74)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 73) (ForAllInputs (DataPushPre (π.pc code 73))) (callEffect (fun _ => (π.sym "f_400510")) (π.pc code 74)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 74⟩) #v[]
    (.terminate (.call ⟨.fn "f_400510", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 25, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (cmpRaxImm32Effect (π.pc code 69) 0x7fffffff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 69) (cmpRaxImm32Effect (π.pc code 69) 0x7fffffff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (cmpRaxImm32Effect (π.pc code 69) 0x7fffffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (cmpR64Imm8Effect (π.pc code 67) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (cmpR64Imm8Effect (π.pc code 67) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (callEffect (fun _ => (π.sym "f_400390")) (π.pc code 67)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 66) (ForAllInputs (DataPushPre (π.pc code 66))) (callEffect (fun _ => (π.sym "f_400390")) (π.pc code 67)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 67⟩) #v[]
    (.terminate (.call ⟨.fn "f_400390", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (testR64R64Effect (π.pc code 64) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (testR64R64Effect (π.pc code 64) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 63) (callEffect (fun _ => (π.sym "f_4002e0")) (π.pc code 64)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 63) (ForAllInputs (DataPushPre (π.pc code 63))) (callEffect (fun _ => (π.sym "f_4002e0")) (π.pc code 64)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 64⟩) #v[]
    (.terminate (.call ⟨.fn "f_4002e0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 20, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (testR64R64Effect (π.pc code 61) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (testR64R64Effect (π.pc code 61) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (movR64R64Effect (π.pc code 59) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (movR64R64Effect (π.pc code 59) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 60) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 61)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 60) (ForAllInputs (DataPushPre (π.pc code 60))) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 61)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 61⟩) #v[]
    (.terminate (.call ⟨.fn "f_400220", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 18, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (testR64R64Effect (π.pc code 57) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (testR64R64Effect (π.pc code 57) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (cmpR64Imm8Effect (π.pc code 55) 0 0x2) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (cmpR64Imm8Effect (π.pc code 55) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (cmpR64Imm8Effect (π.pc code 53) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (cmpR64Imm8Effect (π.pc code 53) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (movR32Imm32Effect (π.pc code 49) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movR32Imm32Effect (π.pc code 49) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 50) (movR64R64Effect (π.pc code 50) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (movR64R64Effect (π.pc code 50) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 51) (movR64R64Effect (π.pc code 51) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (movR64R64Effect (π.pc code 51) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 52) (callEffect (fun _ => (π.sym "f_4000c0")) (π.pc code 53)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 52) (ForAllInputs (DataPushPre (π.pc code 52))) (callEffect (fun _ => (π.sym "f_4000c0")) (π.pc code 53)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 53⟩) #v[]
    (.terminate (.call ⟨.fn "f_4000c0", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 61), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 46) (ForAllInputs (DataStorePre (π.pc code 46) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 46) + BitVec.ofNat 64 5)) 1)) (movM8Imm8Effect (π.pc code 46) (.sib 4 none 0 (.d8 0x8)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 47) (leaR64Effect (π.pc code 47) 3 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (leaR64Effect (π.pc code 47) 3 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (fun _ => nopEffect (π.pc code 48) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 56), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64Imm64Effect (π.pc code 40) 0 0xa52454b52414d) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64Imm64Effect (π.pc code 40) 0 0xa52454b52414d) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 41) (xorR64M64Effect (π.pc code 41) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 4] []) (.reg (.gpr 0))) #v[55, 4]
    (.letOp (n := 58) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 41) + BitVec.ofNat 64 5)) 8)) (xorR64M64Effect (π.pc code 41) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 59) (.out (π.pc code 42) (movR64Imm64Effect (π.pc code 42) 1 0x2d4649452d52445a) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR64Imm64Effect (π.pc code 42) 1 0x2d4649452d52445a) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 43) (xorR64M64Effect (π.pc code 43) 1 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 4] []) (.reg (.gpr 1))) #v[59, 4]
    (.letOp (n := 62) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 43) + BitVec.ofNat 64 5)) 8)) (xorR64M64Effect (π.pc code 43) 1 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 63) (.out (π.pc code 44) (orR64R64Effect (π.pc code 44) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[61, 57]
    (.letOp (n := 64) (.out (π.pc code 44) (orR64R64Effect (π.pc code 44) 1 0) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 0] []) (.flag .ZF)) #v[61, 57]
    (.letOp (n := 65) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (orR64R64Effect (π.pc code 44) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[61, 57]
    (.letOp (n := 66) (.pure (condOp 5)) #v[64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 4, RegMap.args [(0, 57), (1, 63), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 12, RegMap.args [(0, 57), (1, 63), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (addR64R64Effect (π.pc code 37) 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 0] []) (.reg (.gpr 15))) #v[15, 0]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (addR64R64Effect (π.pc code 37) 15 0) (Reg.operands [.gpr 15, .gpr 0] [])) #v[15, 0]
    (.letOp (n := 57) (.out (π.pc code 38) (subR64R64Effect (π.pc code 38) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0] []) (.reg (.gpr 3))) #v[3, 0]
    (.letOp (n := 58) (.out (π.pc code 38) (subR64R64Effect (π.pc code 38) 3 0) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 0] []) (.flag .ZF)) #v[3, 0]
    (.letOp (n := 59) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (subR64R64Effect (π.pc code 38) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 60) (.pure (condOp 5)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (cmpR64R64Effect (π.pc code 35) 3 0) (EffectPart.reads (.flag .CF) [.gpr 3, .gpr 0] []) (.flag .CF)) #v[3, 0]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (cmpR64R64Effect (π.pc code 35) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (testR64R64Effect (π.pc code 33) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.out (π.pc code 33) (testR64R64Effect (π.pc code 33) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 33) (testR64R64Effect (π.pc code 33) 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (testR64R64Effect (π.pc code 33) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (cmpR64Imm8Effect (π.pc code 31) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (cmpR64Imm8Effect (π.pc code 31) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 6 15) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 6 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 29) (movR64R64Effect (π.pc code 29) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR64R64Effect (π.pc code 29) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 30) (callEffect (fun _ => (π.sym "f_4000c0")) (π.pc code 31)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 30) (ForAllInputs (DataPushPre (π.pc code 30))) (callEffect (fun _ => (π.sym "f_4000c0")) (π.pc code 31)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 31⟩) #v[]
    (.terminate (.call ⟨.fn "f_4000c0", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 22) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 22) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 23) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 23) (.sib 4 none 0 (.d8 0x10)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 24) (movR32Imm32Effect (π.pc code 24) 5 3 0x10) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR32Imm32Effect (π.pc code 24) 5 3 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 25) (leaR64Effect (π.pc code 25) 15 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (leaR64Effect (π.pc code 25) 15 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (fun _ => nopEffect (π.pc code 26) 15) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 0), (1, 1), (3, 57), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (addR64Imm8Effect (π.pc code 14) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (addR64Imm8Effect (π.pc code 14) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 15) (popR64Effect (π.pc code 15) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 15) (popR64Effect (π.pc code 15) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 15) (ForAllInputs (DataPopPre (π.pc code 15))) (popR64Effect (π.pc code 15) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 16) (ForAllInputs (DataPopPre (π.pc code 16))) (popR64Effect (π.pc code 16) 2 12) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 17) (popR64Effect (π.pc code 17) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 17) (popR64Effect (π.pc code 17) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 17) (ForAllInputs (DataPopPre (π.pc code 17))) (popR64Effect (π.pc code 17) 2 13) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 18) (popR64Effect (π.pc code 18) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 18) (popR64Effect (π.pc code 18) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 18) (ForAllInputs (DataPopPre (π.pc code 18))) (popR64Effect (π.pc code 18) 2 14) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 19) (popR64Effect (π.pc code 19) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 19) (popR64Effect (π.pc code 19) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 19) (ForAllInputs (DataPopPre (π.pc code 19))) (popR64Effect (π.pc code 19) 2 15) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 20) (popR64Effect (π.pc code 20) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 20) (popR64Effect (π.pc code 20) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 20) (ForAllInputs (DataPopPre (π.pc code 20))) (popR64Effect (π.pc code 20) 1 5) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 21) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 21) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 21) (ForAllInputs (DataRetPre (π.pc code 21))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 72), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 60), (13, 63), (14, 66), (15, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0] []) (.reg (.gpr 14))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 14 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 12) (cmpRaxImm32Effect (π.pc code 12) 0x7fffffff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 58) (.out (π.pc code 12) (cmpRaxImm32Effect (π.pc code 12) 0x7fffffff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (cmpRaxImm32Effect (π.pc code 12) 0x7fffffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (cmpR64Imm8Effect (π.pc code 9) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR64Imm8Effect (π.pc code 9) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (callEffect (fun _ => (π.sym "f_400370")) (π.pc code 9)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (callEffect (fun _ => (π.sym "f_400370")) (π.pc code 9)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 9⟩) #v[]
    (.terminate (.call ⟨.fn "f_400370", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[57, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[57, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[63, 3]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[63, 3]
    (.letOp (n := 67) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x28) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (fun _ => nopEffect (π.pc code 7) 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) (.node (b127 π) .nil .nil) .nil) (.node (b95 π) .nil .nil)) (.node (b47 π) (.node
    (b79 π) (.node (b143 π) .nil .nil) .nil) (.node (b111 π) .nil .nil))) (.node (b23 π) (.node
    (b39 π) (.node (b71 π) (.node (b135 π) .nil .nil) .nil) (.node (b103 π) .nil .nil)) (.node
    (b55 π) (.node (b87 π) .nil .nil) (.node (b119 π) .nil .nil)))) (.node (b11 π) (.node (b19 π)
    (.node (b35 π) (.node (b67 π) (.node (b131 π) .nil .nil) .nil) (.node (b99 π) .nil .nil))
    (.node (b51 π) (.node (b83 π) .nil .nil) (.node (b115 π) .nil .nil))) (.node (b27 π) (.node
    (b43 π) (.node (b75 π) (.node (b139 π) .nil .nil) .nil) (.node (b107 π) .nil .nil)) (.node
    (b59 π) (.node (b91 π) .nil .nil) (.node (b123 π) .nil .nil))))) (.node (b5 π) (.node (b9 π)
    (.node (b17 π) (.node (b33 π) (.node (b65 π) (.node (b129 π) .nil .nil) .nil) (.node
    (b97 π) .nil .nil)) (.node (b49 π) (.node (b81 π) .nil .nil) (.node (b113 π) .nil .nil)))
    (.node (b25 π) (.node (b41 π) (.node (b73 π) (.node (b137 π) .nil .nil) .nil) (.node
    (b105 π) .nil .nil)) (.node (b57 π) (.node (b89 π) .nil .nil) (.node (b121 π) .nil .nil))))
    (.node (b13 π) (.node (b21 π) (.node (b37 π) (.node (b69 π) (.node (b133 π) .nil .nil) .nil)
    (.node (b101 π) .nil .nil)) (.node (b53 π) (.node (b85 π) .nil .nil) (.node
    (b117 π) .nil .nil))) (.node (b29 π) (.node (b45 π) (.node (b77 π) (.node
    (b141 π) .nil .nil) .nil) (.node (b109 π) .nil .nil)) (.node (b61 π) (.node (b93 π) .nil .nil)
    (.node (b125 π) .nil .nil)))))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π)
    (.node (b32 π) (.node (b64 π) (.node (b128 π) .nil .nil) .nil) (.node (b96 π) .nil .nil))
    (.node (b48 π) (.node (b80 π) .nil .nil) (.node (b112 π) .nil .nil))) (.node (b24 π) (.node
    (b40 π) (.node (b72 π) (.node (b136 π) .nil .nil) .nil) (.node (b104 π) .nil .nil)) (.node
    (b56 π) (.node (b88 π) .nil .nil) (.node (b120 π) .nil .nil)))) (.node (b12 π) (.node (b20 π)
    (.node (b36 π) (.node (b68 π) (.node (b132 π) .nil .nil) .nil) (.node (b100 π) .nil .nil))
    (.node (b52 π) (.node (b84 π) .nil .nil) (.node (b116 π) .nil .nil))) (.node (b28 π) (.node
    (b44 π) (.node (b76 π) (.node (b140 π) .nil .nil) .nil) (.node (b108 π) .nil .nil)) (.node
    (b60 π) (.node (b92 π) .nil .nil) (.node (b124 π) .nil .nil))))) (.node (b6 π) (.node (b10 π)
    (.node (b18 π) (.node (b34 π) (.node (b66 π) (.node (b130 π) .nil .nil) .nil) (.node
    (b98 π) .nil .nil)) (.node (b50 π) (.node (b82 π) .nil .nil) (.node (b114 π) .nil .nil)))
    (.node (b26 π) (.node (b42 π) (.node (b74 π) (.node (b138 π) .nil .nil) .nil) (.node
    (b106 π) .nil .nil)) (.node (b58 π) (.node (b90 π) .nil .nil) (.node (b122 π) .nil .nil))))
    (.node (b14 π) (.node (b22 π) (.node (b38 π) (.node (b70 π) (.node (b134 π) .nil .nil) .nil)
    (.node (b102 π) .nil .nil)) (.node (b54 π) (.node (b86 π) .nil .nil) (.node
    (b118 π) .nil .nil))) (.node (b30 π) (.node (b46 π) (.node (b78 π) (.node
    (b142 π) .nil .nil) .nil) (.node (b110 π) .nil .nil)) (.node (b62 π) (.node (b94 π) .nil .nil)
    (.node (b126 π) .nil .nil)))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_400980", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x400980 : Nat := 0
noncomputable abbrev block_0x400990 : Nat := 1
noncomputable abbrev block_0x400995 : Nat := 2
noncomputable abbrev block_0x40099b : Nat := 3
noncomputable abbrev block_0x4009a6 : Nat := 4
noncomputable abbrev block_0x4009b5 : Nat := 5
noncomputable abbrev block_0x4009e0 : Nat := 6
noncomputable abbrev block_0x4009ee : Nat := 7
noncomputable abbrev block_0x4009f4 : Nat := 8
noncomputable abbrev block_0x4009f9 : Nat := 9
noncomputable abbrev block_0x4009fe : Nat := 10
noncomputable abbrev block_0x400a06 : Nat := 11
noncomputable abbrev block_0x400a2d : Nat := 12
noncomputable abbrev block_0x400a40 : Nat := 13
noncomputable abbrev block_0x400a50 : Nat := 14
noncomputable abbrev block_0x400a56 : Nat := 15
noncomputable abbrev block_0x400a60 : Nat := 16
noncomputable abbrev block_0x400a69 : Nat := 17
noncomputable abbrev block_0x400a71 : Nat := 18
noncomputable abbrev block_0x400a7a : Nat := 19
noncomputable abbrev block_0x400a7f : Nat := 20
noncomputable abbrev block_0x400a88 : Nat := 21
noncomputable abbrev block_0x400a8d : Nat := 22
noncomputable abbrev block_0x400a93 : Nat := 23
noncomputable abbrev block_0x400a9f : Nat := 24
noncomputable abbrev block_0x400aac : Nat := 25
noncomputable abbrev block_0x400ab4 : Nat := 26
noncomputable abbrev block_0x400abc : Nat := 27
noncomputable abbrev block_0x400ac4 : Nat := 28
noncomputable abbrev block_0x400ace : Nat := 29
noncomputable abbrev block_0x400ad8 : Nat := 30
noncomputable abbrev block_0x400b5d : Nat := 31
noncomputable abbrev block_0x400b70 : Nat := 32
noncomputable abbrev block_0x400b7e : Nat := 33
noncomputable abbrev block_0x400b84 : Nat := 34
noncomputable abbrev block_0x400b8d : Nat := 35
noncomputable abbrev block_0x400b96 : Nat := 36
noncomputable abbrev block_0x400b9e : Nat := 37
noncomputable abbrev block_0x400bb9 : Nat := 38
noncomputable abbrev block_0x400bd7 : Nat := 39
noncomputable abbrev block_0x400bde : Nat := 40
noncomputable abbrev block_0x400bec : Nat := 41
noncomputable abbrev block_0x400bf1 : Nat := 42
noncomputable abbrev block_0x400c02 : Nat := 43
noncomputable abbrev block_0x400c09 : Nat := 44
noncomputable abbrev block_0x400c16 : Nat := 45
noncomputable abbrev block_0x400c1b : Nat := 46
noncomputable abbrev block_0x400c29 : Nat := 47
noncomputable abbrev block_0x400c2e : Nat := 48
noncomputable abbrev block_0x400c3c : Nat := 49
noncomputable abbrev block_0x400c41 : Nat := 50
noncomputable abbrev block_0x400c4a : Nat := 51
noncomputable abbrev block_0x400c67 : Nat := 52
noncomputable abbrev block_0x400c6c : Nat := 53
noncomputable abbrev block_0x400c76 : Nat := 54
noncomputable abbrev block_0x400c7b : Nat := 55
noncomputable abbrev block_0x400c85 : Nat := 56
noncomputable abbrev block_0x400c8a : Nat := 57
noncomputable abbrev block_0x400c94 : Nat := 58
noncomputable abbrev block_0x400c99 : Nat := 59
noncomputable abbrev block_0x400ca0 : Nat := 60
noncomputable abbrev block_0x400ca5 : Nat := 61
noncomputable abbrev block_0x400caf : Nat := 62
noncomputable abbrev block_0x400cbd : Nat := 63
noncomputable abbrev block_0x400cca : Nat := 64
noncomputable abbrev block_0x400cd1 : Nat := 65
noncomputable abbrev block_0x400ce2 : Nat := 66
noncomputable abbrev block_0x400cf0 : Nat := 67
noncomputable abbrev block_0x400cf6 : Nat := 68
noncomputable abbrev block_0x400cff : Nat := 69
noncomputable abbrev block_0x400d08 : Nat := 70
noncomputable abbrev block_0x400d10 : Nat := 71
noncomputable abbrev block_0x400d21 : Nat := 72
noncomputable abbrev block_0x400d28 : Nat := 73
noncomputable abbrev block_0x400d32 : Nat := 74
noncomputable abbrev block_0x400d4d : Nat := 75
noncomputable abbrev block_0x400d56 : Nat := 76
noncomputable abbrev block_0x400d7a : Nat := 77
noncomputable abbrev block_0x400d90 : Nat := 78
noncomputable abbrev block_0x400d99 : Nat := 79
noncomputable abbrev block_0x400d9e : Nat := 80
noncomputable abbrev block_0x400da8 : Nat := 81
noncomputable abbrev block_0x400dc3 : Nat := 82
noncomputable abbrev block_0x400dca : Nat := 83
noncomputable abbrev block_0x400dda : Nat := 84
noncomputable abbrev block_0x400de5 : Nat := 85
noncomputable abbrev block_0x400deb : Nat := 86
noncomputable abbrev block_0x400df2 : Nat := 87
noncomputable abbrev block_0x400e1a : Nat := 88
noncomputable abbrev block_0x400e23 : Nat := 89
noncomputable abbrev block_0x400e30 : Nat := 90
noncomputable abbrev block_0x400e4a : Nat := 91
noncomputable abbrev block_0x400e53 : Nat := 92
noncomputable abbrev block_0x400e6b : Nat := 93
noncomputable abbrev block_0x400e75 : Nat := 94
noncomputable abbrev block_0x400e7a : Nat := 95
noncomputable abbrev block_0x400e89 : Nat := 96
noncomputable abbrev block_0x400ea2 : Nat := 97
noncomputable abbrev block_0x400eab : Nat := 98
noncomputable abbrev block_0x400eb5 : Nat := 99
noncomputable abbrev block_0x400ecf : Nat := 100
noncomputable abbrev block_0x400ed8 : Nat := 101
noncomputable abbrev block_0x400edf : Nat := 102
noncomputable abbrev block_0x400eef : Nat := 103
noncomputable abbrev block_0x400efa : Nat := 104
noncomputable abbrev block_0x400f00 : Nat := 105
noncomputable abbrev block_0x400f07 : Nat := 106
noncomputable abbrev block_0x400f2f : Nat := 107
noncomputable abbrev block_0x400f4c : Nat := 108
noncomputable abbrev block_0x400f5b : Nat := 109
noncomputable abbrev block_0x400f61 : Nat := 110
noncomputable abbrev block_0x400f6a : Nat := 111
noncomputable abbrev block_0x400f82 : Nat := 112
noncomputable abbrev block_0x400f8e : Nat := 113
noncomputable abbrev block_0x400f9f : Nat := 114
noncomputable abbrev block_0x400fae : Nat := 115
noncomputable abbrev block_0x400fb8 : Nat := 116
noncomputable abbrev block_0x400fd3 : Nat := 117
noncomputable abbrev block_0x400fdc : Nat := 118
noncomputable abbrev block_0x400fe1 : Nat := 119
noncomputable abbrev block_0x400fe7 : Nat := 120
noncomputable abbrev block_0x400ff3 : Nat := 121
noncomputable abbrev block_0x401005 : Nat := 122
noncomputable abbrev block_0x40100c : Nat := 123
noncomputable abbrev block_0x40101c : Nat := 124
noncomputable abbrev block_0x401027 : Nat := 125
noncomputable abbrev block_0x40102d : Nat := 126
noncomputable abbrev block_0x401034 : Nat := 127
noncomputable abbrev block_0x40105c : Nat := 128
noncomputable abbrev block_0x401080 : Nat := 129
noncomputable abbrev block_0x40108a : Nat := 130
noncomputable abbrev block_0x401091 : Nat := 131
noncomputable abbrev block_0x4010e8 : Nat := 132
noncomputable abbrev block_0x4010ef : Nat := 133
noncomputable abbrev block_0x4010ff : Nat := 134
noncomputable abbrev block_0x40110a : Nat := 135
noncomputable abbrev block_0x401110 : Nat := 136
noncomputable abbrev block_0x401117 : Nat := 137
noncomputable abbrev block_0x40113f : Nat := 138
noncomputable abbrev block_0x40114b : Nat := 139
noncomputable abbrev block_0x40116f : Nat := 140
noncomputable abbrev block_0x401174 : Nat := 141
noncomputable abbrev block_0x401183 : Nat := 142
noncomputable abbrev block_0x401192 : Nat := 143

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 144 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 144 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_400980
