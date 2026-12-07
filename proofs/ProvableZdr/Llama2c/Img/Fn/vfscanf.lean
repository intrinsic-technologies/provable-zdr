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
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.vfscanf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x41, 0x57, 0x49, 0x89, 0xFF, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x49, 0x89, 0xF4, 0x55, 0x53,
    0x48, 0x89, 0xD3, 0x48, 0x81, 0xEC, 0x68, 0x01, 0x00, 0x00, 0x8B, 0x87, 0x8C, 0x00, 0x00, 0x00,
    0x85, 0xC0, 0x79, 0x28, 0x48, 0x83, 0x7F, 0x08, 0x00, 0x74, 0x0A, 0xC7, 0x44, 0x24, 0x08, 0x00,
    0x00, 0x00, 0x00, 0xEB, 0x2B, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x83, 0x7F, 0x08, 0x00, 0xBD,
    0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x84, 0xAF, 0x00, 0x00, 0x00, 0xEB, 0xDF, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x49, 0x83, 0x7F, 0x08, 0x00, 0x89, 0x44, 0x24, 0x08, 0x0F, 0x84, 0xAD, 0x00, 0x00, 0x00,
    0x45, 0x31, 0xED, 0x31, 0xED, 0x41, 0x0F, 0xB6, 0x04, 0x24, 0x84, 0xC0, 0x74, 0x7F, 0x0F, 0xB6,
    0xD0, 0x83, 0xEA, 0x09, 0x83, 0xFA, 0x04, 0x0F, 0x86, 0xC3, 0x00, 0x00, 0x00, 0x3C, 0x20, 0x0F,
    0x84, 0xBB, 0x00, 0x00, 0x00, 0x3C, 0x25, 0x75, 0x0E, 0x41, 0x0F, 0xB6, 0x44, 0x24, 0x01, 0x3C,
    0x25, 0x0F, 0x85, 0xC8, 0x01, 0x00, 0x00, 0x31, 0xF6, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x41, 0x0F, 0xB6, 0x14, 0x24, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x8B, 0xB7, 0xB8, 0x00, 0x00,
    0x00, 0x80, 0xFA, 0x25, 0x0F, 0x84, 0x22, 0x01, 0x00, 0x00, 0x48, 0x39, 0xF0, 0x0F, 0x84, 0x70,
    0x01, 0x00, 0x00, 0x48, 0x8D, 0x70, 0x01, 0x49, 0x89, 0x77, 0x08, 0x0F, 0xB6, 0x00, 0x39, 0xC2,
    0x0F, 0x84, 0x6F, 0x01, 0x00, 0x00, 0x49, 0x83, 0xBF, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x05,
    0x49, 0x83, 0x6F, 0x08, 0x01, 0x85, 0xC0, 0x0F, 0x88, 0x96, 0x0C, 0x00, 0x00, 0x8B, 0x44, 0x24,
    0x08, 0x85, 0xC0, 0x0F, 0x85, 0xAF, 0x0C, 0x00, 0x00, 0x48, 0x81, 0xC4, 0x68, 0x01, 0x00, 0x00,
    0x89, 0xE8, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0x4C, 0x89, 0xFF,
    0xBD, 0xFF, 0xFF, 0xFF, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x83, 0x7F, 0x08, 0x00, 0x74,
    0xCC, 0xE9, 0x3A, 0xFF, 0xFF, 0xFF, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x40, 0x00,
    0x41, 0x0F, 0xB6, 0x44, 0x24, 0x01, 0x4D, 0x89, 0xE6, 0x4D, 0x8D, 0x64, 0x24, 0x01, 0x89, 0xC2,
    0x83, 0xE8, 0x09, 0x83, 0xF8, 0x04, 0x76, 0xE8, 0x80, 0xFA, 0x20, 0x74, 0xE3, 0x31, 0xF6, 0x4C,
    0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x00,
    0x49, 0x8B, 0x47, 0x08, 0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00, 0x74, 0x45, 0x48, 0x8D, 0x50,
    0x01, 0x49, 0x89, 0x57, 0x08, 0x0F, 0xB6, 0x00, 0x8D, 0x50, 0xF7, 0x83, 0xFA, 0x04, 0x76, 0xE0,
    0x83, 0xF8, 0x20, 0x74, 0xDB, 0x49, 0x83, 0xBF, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x47,
    0x08, 0x78, 0x08, 0x48, 0x83, 0xE8, 0x01, 0x49, 0x89, 0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x49,
    0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x49, 0x01, 0xC5, 0x4D, 0x8D, 0x66, 0x01, 0xE9, 0x93, 0xFE,
    0xFF, 0xFF, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xBC, 0x4D, 0x8D, 0x74, 0x24,
    0x01, 0xEB, 0x21, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x2B, 0x66, 0x66, 0x2E,
    0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x49, 0x8B, 0x47, 0x08, 0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00, 0x74, 0xD6, 0x48, 0x8D, 0x50,
    0x01, 0x49, 0x89, 0x57, 0x08, 0x0F, 0xB6, 0x00, 0x8D, 0x50, 0xF7, 0x83, 0xFA, 0x04, 0x76, 0xE0,
    0x83, 0xF8, 0x20, 0x74, 0xDB, 0x41, 0x0F, 0xB6, 0x54, 0x24, 0x01, 0x4D, 0x89, 0xF4, 0xE9, 0x9B,
    0xFE, 0xFF, 0xFF, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0F, 0xB6, 0x14, 0x24,
    0xE9, 0x89, 0xFE, 0xFF, 0xFF, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x4D, 0x89, 0xE6,
    0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x49, 0x01, 0xC5, 0xE9, 0x6A, 0xFF, 0xFF, 0xFF, 0x3C,
    0x2A, 0x74, 0x36, 0x0F, 0xB6, 0xF0, 0x8D, 0x56, 0xD0, 0x83, 0xFA, 0x09, 0x77, 0x08, 0x41, 0x80,
    0x7C, 0x24, 0x02, 0x24, 0x74, 0x3A, 0x8B, 0x13, 0x83, 0xFA, 0x2F, 0x77, 0x50, 0x89, 0xD7, 0x83,
    0xC2, 0x08, 0x48, 0x03, 0x7B, 0x10, 0x89, 0x13, 0x48, 0x8B, 0x0F, 0x49, 0x8D, 0x54, 0x24, 0x01,
    0x48, 0x89, 0x0C, 0x24, 0x45, 0x31, 0xE4, 0xEB, 0x59, 0x41, 0x0F, 0xB6, 0x74, 0x24, 0x02, 0x48,
    0xC7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00, 0x49, 0x8D, 0x54, 0x24, 0x02, 0x89, 0xF0, 0xEB, 0xE4,
    0x89, 0xD6, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0F, 0xB6, 0x74, 0x24, 0x03,
    0x49, 0x8D, 0x54, 0x24, 0x03, 0x48, 0x89, 0x04, 0x24, 0x89, 0xF0, 0xEB, 0xC7, 0x48, 0x8B, 0x7B,
    0x08, 0x48, 0x8D, 0x57, 0x08, 0x48, 0x89, 0x53, 0x08, 0xEB, 0xAD, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x43, 0x8D, 0x04, 0xA4, 0x44, 0x8D, 0x64, 0x46, 0xD0, 0x0F, 0xB6, 0x72, 0x01, 0x4C, 0x89, 0xCA,
    0x89, 0xF0, 0x8D, 0x4E, 0xD0, 0x4C, 0x8D, 0x4A, 0x01, 0x83, 0xF9, 0x09, 0x76, 0xE2, 0xC7, 0x44,
    0x24, 0x10, 0x00, 0x00, 0x00, 0x00, 0x3C, 0x6D, 0x74, 0x6D, 0x4D, 0x89, 0xCE, 0x3C, 0x6A, 0x0F,
    0x87, 0x2B, 0x01, 0x00, 0x00, 0x3C, 0x52, 0x0F, 0x86, 0x8A, 0x00, 0x00, 0x00, 0x8D, 0x48, 0xAD,
    0xBE, 0x01, 0x00, 0x00, 0x00, 0x48, 0xD3, 0xE6, 0xF7, 0xC6, 0x21, 0x41, 0x5F, 0x00, 0x0F, 0x85,
    0xD3, 0x00, 0x00, 0x00, 0x3C, 0x6A, 0x0F, 0x84, 0xD5, 0x01, 0x00, 0x00, 0x3C, 0x68, 0x0F, 0x84,
    0xDE, 0x01, 0x00, 0x00, 0x85, 0xED, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x44, 0xE8, 0xEB, 0x02,
    0xDD, 0xD8, 0x8B, 0x4C, 0x24, 0x10, 0x85, 0xC9, 0x0F, 0x84, 0x8F, 0xFD, 0xFF, 0xFF, 0x48, 0x8B,
    0x7C, 0x24, 0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x20, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0xE9, 0x76, 0xFD, 0xFF, 0xFF, 0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00,
    0x31, 0xC0, 0x48, 0x83, 0x3C, 0x24, 0x00, 0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00,
    0x0F, 0x95, 0xC0, 0x89, 0x44, 0x24, 0x10, 0x0F, 0xB6, 0x42, 0x01, 0x4C, 0x89, 0xCA, 0x4D, 0x8D,
    0x49, 0x01, 0xE9, 0x63, 0xFF, 0xFF, 0xFF, 0x3C, 0x4C, 0x75, 0x11, 0xC7, 0x44, 0x24, 0x14, 0x02,
    0x00, 0x00, 0x00, 0x0F, 0xB6, 0x42, 0x01, 0xE9, 0xC7, 0x00, 0x00, 0x00, 0x77, 0x86, 0x3C, 0x43,
    0x0F, 0x84, 0x46, 0x02, 0x00, 0x00, 0x77, 0x66, 0x3C, 0x41, 0x0F, 0x85, 0x74, 0xFF, 0xFF, 0xFF,
    0xC7, 0x44, 0x24, 0x0C, 0x41, 0x00, 0x00, 0x00, 0x49, 0x89, 0xD6, 0xC7, 0x44, 0x24, 0x14, 0x00,
    0x00, 0x00, 0x00, 0xE9, 0x9D, 0x01, 0x00, 0x00, 0x0F, 0xB6, 0xF8, 0x89, 0x7C, 0x24, 0x0C, 0x3C,
    0x6E, 0x0F, 0x84, 0xFB, 0x01, 0x00, 0x00, 0xC7, 0x44, 0x24, 0x14, 0x00, 0x00, 0x00, 0x00, 0x49]

noncomputable def bytes1 : List UInt8 :=
  [0x89, 0xD6, 0xE9, 0x7E, 0x01, 0x00, 0x00, 0x89, 0xC1, 0x83, 0xE1, 0x2F, 0x80, 0xF9, 0x03, 0x0F,
    0x84, 0x4B, 0x01, 0x00, 0x00, 0x3C, 0x63, 0x0F, 0x84, 0xFC, 0x01, 0x00, 0x00, 0x89, 0x44, 0x24,
    0x0C, 0x49, 0x89, 0xD6, 0xC7, 0x44, 0x24, 0x14, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x7D, 0x8D, 0x48,
    0xBB, 0x80, 0xF9, 0x02, 0x0F, 0x87, 0x0A, 0xFF, 0xFF, 0xFF, 0x89, 0x44, 0x24, 0x0C, 0xEB, 0xB7,
    0x8D, 0x48, 0x94, 0x80, 0xF9, 0x0E, 0x0F, 0x87, 0xF8, 0xFE, 0xFF, 0xFF, 0xBE, 0x01, 0x00, 0x00,
    0x00, 0x48, 0xD3, 0xE6, 0x48, 0x89, 0xF1, 0xF7, 0xC6, 0x9C, 0x12, 0x00, 0x00, 0x75, 0x89, 0xF6,
    0xC5, 0x41, 0x75, 0x13, 0x83, 0xE1, 0x01, 0x0F, 0x84, 0xD7, 0xFE, 0xFF, 0xFF, 0x80, 0x7A, 0x01,
    0x6C, 0x0F, 0x84, 0xD4, 0x00, 0x00, 0x00, 0xC7, 0x44, 0x24, 0x14, 0x01, 0x00, 0x00, 0x00, 0x0F,
    0xB6, 0x42, 0x01, 0x89, 0xC2, 0x83, 0xE2, 0x2F, 0x80, 0xFA, 0x03, 0x0F, 0x84, 0xD2, 0x00, 0x00,
    0x00, 0x0F, 0xB6, 0xC8, 0x89, 0x4C, 0x24, 0x0C, 0x3C, 0x63, 0x0F, 0x84, 0x8E, 0x01, 0x00, 0x00,
    0x83, 0x7C, 0x24, 0x0C, 0x6E, 0x0F, 0x84, 0xB3, 0x01, 0x00, 0x00, 0x83, 0x7C, 0x24, 0x0C, 0x5B,
    0x0F, 0x85, 0xCF, 0x00, 0x00, 0x00, 0x49, 0x63, 0xC4, 0x4C, 0x89, 0xFF, 0x48, 0x89, 0xC6, 0x48,
    0x89, 0x44, 0x24, 0x28, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x3B, 0x87,
    0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0xD5, 0x01, 0x00, 0x00, 0x48, 0x83, 0xC0, 0x01, 0x49, 0x89,
    0x47, 0x08, 0x49, 0x83, 0xBF, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x78, 0x05, 0x49, 0x83, 0x6F, 0x08,
    0x01, 0x8B, 0x44, 0x24, 0x0C, 0x83, 0xE8, 0x41, 0x83, 0xF8, 0x37, 0x0F, 0x87, 0x60, 0x08, 0x00,
    0x00, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x48, 0x63, 0x04, 0x82, 0x48, 0x01, 0xD0, 0xFF,
    0xE0, 0xC7, 0x44, 0x24, 0x14, 0x03, 0x00, 0x00, 0x00, 0x0F, 0xB6, 0x42, 0x01, 0xE9, 0x61, 0xFF,
    0xFF, 0xFF, 0x0F, 0xB6, 0x42, 0x01, 0xC7, 0x44, 0x24, 0x14, 0xFF, 0xFF, 0xFF, 0xFF, 0x3C, 0x68,
    0x0F, 0x85, 0x4D, 0xFF, 0xFF, 0xFF, 0xC7, 0x44, 0x24, 0x14, 0xFE, 0xFF, 0xFF, 0xFF, 0x0F, 0xB6,
    0x42, 0x02, 0x4C, 0x8D, 0x72, 0x02, 0xE9, 0x38, 0xFF, 0xFF, 0xFF, 0xC7, 0x44, 0x24, 0x14, 0x03,
    0x00, 0x00, 0x00, 0x0F, 0xB6, 0x42, 0x02, 0x4C, 0x8D, 0x72, 0x02, 0xE9, 0x23, 0xFF, 0xFF, 0xFF,
    0x49, 0x89, 0xD6, 0x83, 0xC8, 0x20, 0x3C, 0x63, 0x0F, 0x84, 0xB8, 0x00, 0x00, 0x00, 0x3C, 0x6E,
    0x0F, 0x84, 0xD1, 0x00, 0x00, 0x00, 0x0F, 0xB6, 0xC0, 0xC7, 0x44, 0x24, 0x14, 0x01, 0x00, 0x00,
    0x00, 0x89, 0x44, 0x24, 0x0C, 0x31, 0xF6, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66,
    0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x49, 0x8B, 0x47, 0x08, 0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0xF1, 0x00, 0x00,
    0x00, 0x48, 0x8D, 0x50, 0x01, 0x49, 0x89, 0x57, 0x08, 0x0F, 0xB6, 0x00, 0x8D, 0x50, 0xF7, 0x83,
    0xFA, 0x04, 0x76, 0xDC, 0x83, 0xF8, 0x20, 0x74, 0xD7, 0x49, 0x83, 0xBF, 0xC0, 0x00, 0x00, 0x00,
    0x00, 0x49, 0x8B, 0x47, 0x08, 0x78, 0x08, 0x48, 0x83, 0xE8, 0x01, 0x49, 0x89, 0x47, 0x08, 0x49,
    0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x49, 0x01, 0xC5, 0xE9, 0xC4, 0xFE,
    0xFF, 0xFF, 0x48, 0x83, 0x3C, 0x24, 0x00, 0x49, 0x89, 0xD6, 0x0F, 0x84, 0xC9, 0xFB, 0xFF, 0xFF,
    0x48, 0x8B, 0x04, 0x24, 0x44, 0x89, 0x28, 0xE9, 0xBD, 0xFB, 0xFF, 0xFF, 0xC7, 0x44, 0x24, 0x14,
    0x01, 0x00, 0x00, 0x00, 0x49, 0x89, 0xD6, 0xEB, 0x15, 0xC7, 0x44, 0x24, 0x14, 0x00, 0x00, 0x00,
    0x00, 0x49, 0x89, 0xD6, 0xEB, 0x08, 0xC7, 0x44, 0x24, 0x14, 0x01, 0x00, 0x00, 0x00, 0x45, 0x85,
    0xE4, 0xB8, 0x01, 0x00, 0x00, 0x00, 0xC7, 0x44, 0x24, 0x0C, 0x63, 0x00, 0x00, 0x00, 0x44, 0x0F,
    0x4E, 0xE0, 0xE9, 0x6F, 0xFE, 0xFF, 0xFF, 0x48, 0x83, 0x3C, 0x24, 0x00, 0x0F, 0x84, 0x77, 0xFB,
    0xFF, 0xFF, 0x48, 0x8B, 0x04, 0x24, 0x4C, 0x89, 0x28, 0xE9, 0x6B, 0xFB, 0xFF, 0xFF, 0x48, 0x83,
    0x3C, 0x24, 0x00, 0x0F, 0x84, 0x60, 0xFB, 0xFF, 0xFF, 0x8B, 0x44, 0x24, 0x14, 0x83, 0xC0, 0x02,
    0x83, 0xF8, 0x05, 0x0F, 0x87, 0x50, 0xFB, 0xFF, 0xFF, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x63, 0x04, 0x82, 0x48, 0x01, 0xD0, 0xFF, 0xE0, 0x48, 0x8B, 0x04, 0x24, 0x44, 0x88, 0x28,
    0xE9, 0x34, 0xFB, 0xFF, 0xFF, 0x48, 0x8B, 0x04, 0x24, 0x66, 0x44, 0x89, 0x28, 0xE9, 0x27, 0xFB,
    0xFF, 0xFF, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x0D, 0xFF, 0xFF, 0xFF, 0x4C,
    0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x0F, 0x89, 0x23, 0xFE, 0xFF, 0xFF, 0xE9,
    0x80, 0xFC, 0xFF, 0xFF, 0x8B, 0x44, 0x24, 0x0C, 0x83, 0xE0, 0xEF, 0x83, 0xF8, 0x63, 0x75, 0x73,
    0x48, 0x8D, 0x7C, 0x24, 0x50, 0xBA, 0x01, 0x01, 0x00, 0x00, 0xBE, 0xFF, 0xFF, 0xFF, 0xFF, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x83, 0x7C, 0x24, 0x0C, 0x73, 0xC6, 0x44, 0x24, 0x50, 0x00, 0x74, 0x36,
    0x41, 0x8D, 0x44, 0x24, 0x01, 0x48, 0x89, 0x44, 0x24, 0x30, 0x83, 0x7C, 0x24, 0x14, 0x01, 0x0F,
    0x84, 0x3C, 0x01, 0x00, 0x00, 0x44, 0x8B, 0x44, 0x24, 0x10, 0x45, 0x85, 0xC0, 0x0F, 0x85, 0xA3,
    0x02, 0x00, 0x00, 0x45, 0x31, 0xD2, 0x48, 0x83, 0x3C, 0x24, 0x00, 0x0F, 0x85, 0x67, 0x03, 0x00,
    0x00, 0xE9, 0x2F, 0x04, 0x00, 0x00, 0xC7, 0x44, 0x24, 0x5A, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x44,
    0x24, 0x5E, 0x00, 0xC6, 0x44, 0x24, 0x71, 0x00, 0x48, 0xC7, 0x44, 0x24, 0x30, 0x1F, 0x00, 0x00,
    0x00, 0xEB, 0xB7, 0x41, 0x80, 0x7E, 0x01, 0x5E, 0x74, 0x38, 0x49, 0x83, 0xC6, 0x01, 0x31, 0xF6,
    0xBA, 0x01, 0x01, 0x00, 0x00, 0x48, 0x8D, 0x7C, 0x24, 0x50, 0x89, 0x74, 0x24, 0x30, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x41, 0x0F, 0xB6, 0x16, 0xC6, 0x44, 0x24, 0x50, 0x00, 0x8B, 0x74, 0x24, 0x30,
    0x80, 0xFA, 0x2D, 0x74, 0x18, 0x80, 0xFA, 0x5D, 0x74, 0x27, 0x83, 0xF6, 0x01, 0xE9, 0x93, 0x00,
    0x00, 0x00, 0x49, 0x83, 0xC6, 0x02, 0xBE, 0x01, 0x00, 0x00, 0x00, 0xEB, 0xC3, 0x89, 0xF0, 0x41,
    0x0F, 0xB6, 0x56, 0x01, 0x49, 0x83, 0xC6, 0x01, 0x83, 0xF0, 0x01, 0x88, 0x44, 0x24, 0x7E, 0xEB,
    0xD9, 0x89, 0xF0, 0x41, 0x0F, 0xB6, 0x56, 0x01, 0x49, 0x83, 0xC6, 0x01, 0x83, 0xF0, 0x01, 0x88,
    0x84, 0x24, 0xAE, 0x00, 0x00, 0x00, 0xEB, 0xC2, 0x84, 0xC9, 0x74, 0x05, 0x80, 0xF9, 0x5D, 0x75,
    0x20, 0x40, 0x88, 0x74, 0x24, 0x7E, 0x80, 0xF9, 0x5D, 0x0F, 0x85, 0x75, 0xFB, 0xFF, 0xFF, 0x48,
    0xC7, 0x44, 0x24, 0x30, 0x1F, 0x00, 0x00, 0x00, 0x49, 0x83, 0xC6, 0x01, 0xE9, 0x19, 0xFF, 0xFF,
    0xFF, 0x41, 0x0F, 0xB6, 0x56, 0xFF, 0x0F, 0xB6, 0xC1, 0x48, 0x8D, 0x4C, 0x24, 0x51, 0x66, 0x90,
    0x39, 0xD0, 0x7E, 0x0A, 0x40, 0x88, 0x34, 0x11, 0x48, 0x83, 0xC2, 0x01, 0xEB, 0xF2, 0x41, 0x0F]

noncomputable def bytes2 : List UInt8 :=
  [0xB6, 0x56, 0x02, 0x49, 0x83, 0xC6, 0x01, 0x83, 0xC0, 0x01, 0x49, 0x83, 0xC6, 0x01, 0x48, 0x98,
    0x40, 0x88, 0x74, 0x04, 0x50, 0x80, 0xFA, 0x5D, 0x74, 0x19, 0x84, 0xD2, 0x0F, 0x84, 0x22, 0xFB,
    0xFF, 0xFF, 0x41, 0x0F, 0xB6, 0x4E, 0x01, 0x80, 0xFA, 0x2D, 0x74, 0x8C, 0x0F, 0xB6, 0xC2, 0x89,
    0xCA, 0xEB, 0xD4, 0x48, 0xC7, 0x44, 0x24, 0x30, 0x1F, 0x00, 0x00, 0x00, 0xE9, 0xB9, 0xFE, 0xFF,
    0xFF, 0x48, 0x8B, 0x04, 0x24, 0x44, 0x8B, 0x64, 0x24, 0x10, 0x48, 0x89, 0x44, 0x24, 0x20, 0x45,
    0x85, 0xE4, 0x0F, 0x85, 0xE3, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x44, 0x24, 0x43, 0x45, 0x31, 0xD2,
    0x4C, 0x8D, 0x64, 0x24, 0x48, 0x48, 0xC7, 0x44, 0x24, 0x48, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89,
    0x44, 0x24, 0x38, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00, 0x0F, 0x84,
    0xF2, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x50, 0x01, 0x49, 0x89, 0x57, 0x08, 0x0F, 0xB6, 0x10, 0x8D,
    0x42, 0x01, 0x48, 0x98, 0x80, 0x7C, 0x04, 0x50, 0x00, 0x0F, 0x84, 0xF0, 0x00, 0x00, 0x00, 0x48,
    0x8B, 0x74, 0x24, 0x38, 0x88, 0x54, 0x24, 0x43, 0x48, 0x8D, 0x7C, 0x24, 0x44, 0x4C, 0x89, 0xE1,
    0xBA, 0x01, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x54, 0x24, 0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C,
    0x8B, 0x54, 0x24, 0x18, 0x48, 0x83, 0xF8, 0xFE, 0x74, 0xA9, 0x48, 0x83, 0xF8, 0xFF, 0x0F, 0x84,
    0xBE, 0x04, 0x00, 0x00, 0x48, 0x8B, 0x4C, 0x24, 0x20, 0x48, 0x85, 0xC9, 0x74, 0x0C, 0x8B, 0x44,
    0x24, 0x44, 0x42, 0x89, 0x04, 0x91, 0x49, 0x83, 0xC2, 0x01, 0x48, 0x8B, 0x44, 0x24, 0x30, 0x49,
    0x39, 0xC2, 0x0F, 0x85, 0x7B, 0xFF, 0xFF, 0xFF, 0x44, 0x8B, 0x5C, 0x24, 0x10, 0x45, 0x85, 0xDB,
    0x0F, 0x84, 0x6D, 0xFF, 0xFF, 0xFF, 0x48, 0x8D, 0x44, 0x00, 0x01, 0x48, 0x8B, 0x7C, 0x24, 0x20,
    0x4C, 0x89, 0x54, 0x24, 0x18, 0x48, 0x8D, 0x34, 0x85, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44,
    0x24, 0x30, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x74, 0x36, 0x48, 0x89, 0x44, 0x24,
    0x20, 0x4C, 0x8B, 0x54, 0x24, 0x18, 0xE9, 0x38, 0xFF, 0xFF, 0xFF, 0x48, 0x8B, 0x44, 0x24, 0x30,
    0x48, 0x8D, 0x3C, 0x85, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44,
    0x24, 0x20, 0x48, 0x85, 0xC0, 0x0F, 0x85, 0xFD, 0xFE, 0xFF, 0xFF, 0x31, 0xDB, 0x48, 0x89, 0x5C,
    0x24, 0x20, 0x85, 0xED, 0x0F, 0x84, 0x36, 0x04, 0x00, 0x00, 0x31, 0xD2, 0x48, 0x89, 0x54, 0x24,
    0x18, 0xE9, 0xE8, 0xF9, 0xFF, 0xFF, 0x4C, 0x89, 0xFF, 0x4C, 0x89, 0x54, 0x24, 0x18, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x4C, 0x8B, 0x54, 0x24, 0x18, 0x89, 0xC2, 0xE9, 0x00, 0xFF, 0xFF, 0xFF, 0x4C,
    0x89, 0xE7, 0x4C, 0x89, 0x54, 0x24, 0x30, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x0F, 0x84,
    0xEE, 0x03, 0x00, 0x00, 0x45, 0x31, 0xC9, 0x4C, 0x8B, 0x54, 0x24, 0x30, 0x4C, 0x89, 0x4C, 0x24,
    0x18, 0xE9, 0xFE, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x30, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0x85, 0xC0, 0x74, 0x91, 0x45, 0x31, 0xD2, 0xEB, 0x03, 0x49,
    0x89, 0xD2, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00, 0x74, 0x69, 0x48,
    0x8D, 0x50, 0x01, 0x49, 0x89, 0x57, 0x08, 0x0F, 0xB6, 0x00, 0x8D, 0x50, 0x01, 0x48, 0x63, 0xD2,
    0x80, 0x7C, 0x14, 0x50, 0x00, 0x0F, 0x84, 0xB0, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x4C, 0x24, 0x18,
    0x49, 0x8D, 0x52, 0x01, 0x42, 0x88, 0x04, 0x11, 0x48, 0x39, 0x54, 0x24, 0x30, 0x75, 0xC0, 0x48,
    0x8B, 0x44, 0x24, 0x30, 0x48, 0x89, 0xCF, 0x48, 0x89, 0x54, 0x24, 0x38, 0x48, 0x8D, 0x44, 0x00,
    0x01, 0x48, 0x89, 0xC6, 0x48, 0x89, 0x44, 0x24, 0x30, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89,
    0x44, 0x24, 0x20, 0x48, 0x85, 0xC0, 0x0F, 0x84, 0xD9, 0x03, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24,
    0x18, 0x48, 0x8B, 0x54, 0x24, 0x38, 0xEB, 0x87, 0x4C, 0x89, 0xFF, 0x4C, 0x89, 0x54, 0x24, 0x20,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x54, 0x24, 0x20, 0xEB, 0x8E, 0x4C, 0x89, 0xFF, 0x4C,
    0x89, 0x54, 0x24, 0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x54, 0x24, 0x18, 0x8D, 0x50,
    0x01, 0x48, 0x63, 0xD2, 0x80, 0x7C, 0x14, 0x50, 0x00, 0x74, 0x27, 0x48, 0x8B, 0x0C, 0x24, 0x49,
    0x83, 0xC2, 0x01, 0x42, 0x88, 0x44, 0x11, 0xFF, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x3B, 0x87, 0xB8,
    0x00, 0x00, 0x00, 0x74, 0xC7, 0x48, 0x8D, 0x50, 0x01, 0x49, 0x89, 0x57, 0x08, 0x0F, 0xB6, 0x00,
    0xEB, 0xCC, 0x48, 0x8B, 0x04, 0x24, 0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0xC7, 0x44, 0x24, 0x20,
    0x00, 0x00, 0x00, 0x00, 0x49, 0x83, 0xBF, 0xC0, 0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x47, 0x08,
    0x78, 0x08, 0x48, 0x83, 0xE8, 0x01, 0x49, 0x89, 0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x49, 0x03,
    0x87, 0xC8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x77, 0xF8, 0xFF, 0xFF, 0x83, 0x7C, 0x24, 0x0C, 0x63,
    0x0F, 0x84, 0xA3, 0x00, 0x00, 0x00, 0x8B, 0x74, 0x24, 0x10, 0x85, 0xF6, 0x74, 0x17, 0x83, 0x7C,
    0x24, 0x14, 0x01, 0x48, 0x8B, 0x04, 0x24, 0x0F, 0x84, 0xE9, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7C,
    0x24, 0x18, 0x48, 0x89, 0x38, 0x48, 0x8B, 0x44, 0x24, 0x20, 0x48, 0x85, 0xC0, 0x74, 0x08, 0x42,
    0xC7, 0x04, 0x90, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0x7C, 0x24, 0x18, 0x00, 0x0F, 0x84, 0x3E,
    0x02, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x18, 0x42, 0xC6, 0x04, 0x10, 0x00, 0x49, 0x8B, 0x47,
    0x08, 0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0xE9, 0x2F, 0x02, 0x00,
    0x00, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x83, 0xC0, 0x01, 0x48, 0x98, 0x80, 0x7C,
    0x04, 0x50, 0x00, 0x74, 0x1A, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x3B, 0x87, 0xB8, 0x00, 0x00, 0x00,
    0x74, 0xDF, 0x48, 0x8D, 0x50, 0x01, 0x49, 0x89, 0x57, 0x08, 0x0F, 0xB6, 0x00, 0xEB, 0xDA, 0x48,
    0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00, 0x45, 0x31, 0xD2, 0x48, 0xC7, 0x44, 0x24, 0x18,
    0x00, 0x00, 0x00, 0x00, 0xE9, 0x2B, 0xFF, 0xFF, 0xFF, 0x48, 0x39, 0x44, 0x24, 0x28, 0x0F, 0x85,
    0xBE, 0xF7, 0xFF, 0xFF, 0x8B, 0x7C, 0x24, 0x10, 0x85, 0xFF, 0x0F, 0x84, 0xD0, 0x01, 0x00, 0x00,
    0x83, 0x7C, 0x24, 0x14, 0x01, 0x48, 0x8B, 0x04, 0x24, 0x74, 0x1F, 0x48, 0x8B, 0x7C, 0x24, 0x18,
    0x48, 0x89, 0x38, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00,
    0x00, 0x00, 0x49, 0x01, 0xC5, 0xE9, 0x84, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x4C, 0x24, 0x20, 0x48,
    0x89, 0x08, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00,
    0x00, 0x49, 0x01, 0xC5, 0xEB, 0x68, 0x48, 0x8B, 0x4C, 0x24, 0x20, 0x48, 0x89, 0x08, 0xE9, 0x12,
    0xFF, 0xFF, 0xFF, 0x31, 0xD2, 0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF, 0xBE, 0x10, 0x00, 0x00]

noncomputable def bytes3 : List UInt8 :=
  [0x00, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC2, 0x49, 0x8B, 0x47, 0x08,
    0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x31, 0xF7, 0xFF,
    0xFF, 0x83, 0x7C, 0x24, 0x0C, 0x70, 0x0F, 0x85, 0xBE, 0x01, 0x00, 0x00, 0x48, 0x8B, 0x0C, 0x24,
    0x48, 0x85, 0xC9, 0x0F, 0x84, 0x20, 0x01, 0x00, 0x00, 0x48, 0x89, 0x11, 0x49, 0x8B, 0x47, 0x08,
    0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x49, 0x01, 0xC5, 0x83, 0xC5,
    0x01, 0xE9, 0x73, 0xF5, 0xFF, 0xFF, 0x48, 0x8B, 0x04, 0x24, 0x88, 0x10, 0x49, 0x8B, 0x47, 0x08,
    0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x49, 0x01, 0xC5, 0xEB, 0xDE,
    0x48, 0x8B, 0x04, 0x24, 0x66, 0x89, 0x10, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x49,
    0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x49, 0x01, 0xC5, 0xEB, 0xC3, 0x48, 0x8B, 0x04, 0x24, 0x89,
    0x10, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00,
    0x49, 0x01, 0xC5, 0xEB, 0xA9, 0x48, 0x8B, 0x04, 0x24, 0x48, 0x89, 0x10, 0x49, 0x8B, 0x47, 0x08,
    0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x49, 0x01, 0xC5, 0xEB, 0x8E,
    0x8B, 0x74, 0x24, 0x14, 0x31, 0xD2, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x8B,
    0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x6D,
    0xF6, 0xFF, 0xFF, 0x48, 0x83, 0x3C, 0x24, 0x00, 0x74, 0x6D, 0x8B, 0x7C, 0x24, 0x14, 0x83, 0xFF,
    0x01, 0x74, 0x30, 0x83, 0xFF, 0x02, 0x74, 0x42, 0x85, 0xFF, 0x74, 0x0A, 0xDD, 0xD8, 0x49, 0x01,
    0xC5, 0xE9, 0x48, 0xFF, 0xFF, 0xFF, 0x48, 0x8B, 0x04, 0x24, 0xD9, 0x18, 0x49, 0x8B, 0x47, 0x08,
    0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x49, 0x01, 0xC5, 0xE9, 0x2B,
    0xFF, 0xFF, 0xFF, 0x48, 0x8B, 0x04, 0x24, 0xDD, 0x18, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x2B, 0x47,
    0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0xEB, 0xC4, 0x48, 0x8B, 0x04, 0x24, 0xDB, 0x38,
    0x49, 0x8B, 0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x49,
    0x01, 0xC5, 0xE9, 0xF7, 0xFE, 0xFF, 0xFF, 0xDD, 0xD8, 0x49, 0x01, 0xC5, 0xE9, 0x68, 0xF4, 0xFF,
    0xFF, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00,
    0x49, 0x01, 0xC5, 0x48, 0x83, 0x3C, 0x24, 0x00, 0x0F, 0x84, 0x4B, 0xF4, 0xFF, 0xFF, 0xE9, 0xCB,
    0xFE, 0xFF, 0xFF, 0x85, 0xED, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x44, 0xE8, 0xE9, 0x5B, 0xF3,
    0xFF, 0xFF, 0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00, 0xE9, 0xA4, 0xF5, 0xFF, 0xFF,
    0x83, 0xCD, 0xFF, 0xE9, 0xC2, 0xFB, 0xFF, 0xFF, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0xE9, 0x44, 0xF3, 0xFF, 0xFF, 0xBE, 0x08, 0x00, 0x00, 0x00, 0xEB, 0x05, 0xBE, 0x0A, 0x00, 0x00,
    0x00, 0x31, 0xD2, 0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF, 0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x89, 0xC2, 0x49, 0x8B, 0x47, 0x08, 0x49, 0x2B, 0x47, 0x58, 0x49, 0x03, 0x87,
    0xC8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x68, 0xF5, 0xFF, 0xFF, 0x48, 0x83, 0x3C, 0x24, 0x00, 0x0F,
    0x84, 0x64, 0xFF, 0xFF, 0xFF, 0x8B, 0x4C, 0x24, 0x14, 0x83, 0xC1, 0x02, 0x83, 0xF9, 0x05, 0x0F,
    0x87, 0xF9, 0xFE, 0xFF, 0xFF, 0x48, 0x8D, 0x35, 0x00, 0x00, 0x00, 0x00, 0x48, 0x63, 0x0C, 0x8E,
    0x48, 0x01, 0xF1, 0xFF, 0xE1, 0x85, 0xED, 0x0F, 0x85, 0x41, 0xF5, 0xFF, 0xFF, 0x83, 0xCD, 0xFF,
    0xE9, 0x39, 0xF5, 0xFF, 0xFF, 0x31, 0xD2, 0x48, 0xC7, 0xC1, 0xFF, 0xFF, 0xFF, 0xFF, 0x31, 0xF6,
    0x4C, 0x89, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC2, 0x49, 0x8B, 0x47, 0x08, 0x49,
    0x2B, 0x47, 0x58, 0x49, 0x03, 0x87, 0xC8, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x02, 0xF5, 0xFF, 0xFF,
    0xEB, 0x98]

noncomputable def instrs0 : List (Nat × Nat) :=
  [(0x0, 2), (0x2, 3), (0x5, 2), (0x7, 2), (0x9, 2), (0xb, 3), (0xe, 1), (0xf, 1), (0x10, 3),
    (0x13, 7), (0x1a, 6), (0x20, 2), (0x22, 2), (0x24, 5), (0x29, 2), (0x2b, 8), (0x33, 2),
    (0x35, 5), (0x3a, 5), (0x3f, 5), (0x44, 6), (0x4a, 2), (0x4c, 5), (0x51, 5), (0x56, 4),
    (0x5a, 6), (0x60, 3), (0x63, 2), (0x65, 5), (0x6a, 2), (0x6c, 2), (0x6e, 3), (0x71, 3),
    (0x74, 3), (0x77, 6), (0x7d, 2), (0x7f, 6), (0x85, 2), (0x87, 2), (0x89, 6), (0x8f, 2),
    (0x91, 6), (0x97, 2), (0x99, 3), (0x9c, 5), (0xa1, 5), (0xa6, 4), (0xaa, 7), (0xb1, 3),
    (0xb4, 6), (0xba, 3), (0xbd, 6), (0xc3, 4), (0xc7, 4), (0xcb, 3), (0xce, 2), (0xd0, 6),
    (0xd6, 8), (0xde, 2), (0xe0, 5), (0xe5, 2), (0xe7, 6), (0xed, 4), (0xf1, 2), (0xf3, 6),
    (0xf9, 7), (0x100, 2), (0x102, 1), (0x103, 1), (0x104, 2), (0x106, 2), (0x108, 2), (0x10a, 2),
    (0x10c, 1), (0x10d, 3), (0x110, 5), (0x115, 5), (0x11a, 5), (0x11f, 2), (0x121, 5), (0x140, 6),
    (0x146, 3), (0x149, 5), (0x14e, 2), (0x150, 3), (0x153, 3), (0x156, 2), (0x158, 3), (0x15b, 2),
    (0x15d, 2), (0x15f, 3), (0x162, 5), (0x167, 11), (0x172, 11), (0x17d, 3), (0x180, 4),
    (0x184, 7), (0x18b, 2), (0x18d, 4), (0x191, 4), (0x195, 3), (0x198, 3), (0x19b, 3), (0x19e, 2),
    (0x1a0, 3), (0x1a3, 2), (0x1a5, 8), (0x1ad, 4), (0x1b1, 2), (0x1b3, 4), (0x1b7, 4), (0x1bb, 4),
    (0x1bf, 7), (0x1c6, 3), (0x1c9, 4), (0x1cd, 5), (0x1d2, 3), (0x1d5, 5), (0x1da, 2), (0x1dc, 5),
    (0x1e1, 2), (0x1e3, 3), (0x1e6, 5), (0x1eb, 2), (0x200, 4), (0x204, 7), (0x20b, 2), (0x20d, 4),
    (0x211, 4), (0x215, 3), (0x218, 3), (0x21b, 3), (0x21e, 2), (0x220, 3), (0x223, 2), (0x225, 6),
    (0x22b, 3), (0x22e, 5), (0x233, 3), (0x236, 5), (0x23b, 5), (0x240, 5), (0x245, 4), (0x249, 4),
    (0x24d, 3), (0x250, 7), (0x257, 3), (0x25a, 5), (0x25f, 2), (0x261, 2), (0x263, 3), (0x266, 3),
    (0x269, 3), (0x26c, 2), (0x26e, 6), (0x274, 2), (0x276, 2), (0x278, 3), (0x27b, 2), (0x27d, 2),
    (0x27f, 3), (0x282, 4), (0x286, 2), (0x288, 3), (0x28b, 5), (0x290, 4), (0x294, 3), (0x297, 2),
    (0x299, 6), (0x29f, 8), (0x2a7, 5), (0x2ac, 2), (0x2ae, 2), (0x2b0, 2), (0x2b2, 3), (0x2b5, 5),
    (0x2ba, 6), (0x2c0, 5), (0x2c5, 4), (0x2c9, 2), (0x2cb, 2), (0x2cd, 4), (0x2d1, 4), (0x2d5, 4),
    (0x2d9, 2), (0x2e0, 4), (0x2e4, 5), (0x2e9, 4), (0x2ed, 3), (0x2f0, 2), (0x2f2, 3), (0x2f5, 4),
    (0x2f9, 3), (0x2fc, 2), (0x2fe, 8), (0x306, 2), (0x308, 2), (0x30a, 3), (0x30d, 2), (0x30f, 6),
    (0x315, 2), (0x317, 6), (0x31d, 3), (0x320, 5), (0x325, 3), (0x328, 6), (0x32e, 6), (0x334, 2),
    (0x336, 6), (0x33c, 2), (0x33e, 6), (0x344, 2), (0x346, 5), (0x34b, 3), (0x34e, 2), (0x350, 2),
    (0x352, 4), (0x356, 2), (0x358, 6), (0x35e, 5), (0x363, 5), (0x368, 5), (0x36d, 5), (0x372, 5),
    (0x377, 9), (0x380, 2), (0x382, 5), (0x387, 9), (0x390, 3), (0x393, 4), (0x397, 4), (0x39b, 3),
    (0x39e, 4), (0x3a2, 5), (0x3a7, 2), (0x3a9, 2), (0x3ab, 8), (0x3b3, 4), (0x3b7, 5), (0x3bc, 2),
    (0x3be, 2), (0x3c0, 6), (0x3c6, 2), (0x3c8, 2), (0x3ca, 6), (0x3d0, 8), (0x3d8, 3), (0x3db, 8),
    (0x3e3, 5), (0x3e8, 3), (0x3eb, 4), (0x3ef, 2), (0x3f1, 6), (0x3f7, 8), (0x3ff, 3), (0x402, 5),
    (0x407, 2), (0x409, 3), (0x40c, 3), (0x40f, 6), (0x415, 2), (0x417, 6), (0x41d, 4), (0x421, 3),
    (0x424, 8), (0x42c, 2), (0x42e, 3), (0x431, 3), (0x434, 6), (0x43a, 4), (0x43e, 2), (0x440, 3),
    (0x443, 3), (0x446, 6), (0x44c, 5), (0x451, 3), (0x454, 3), (0x457, 6), (0x45d, 2), (0x45f, 3),
    (0x462, 2), (0x464, 3), (0x467, 6), (0x46d, 4), (0x471, 6), (0x477, 8), (0x47f, 4), (0x483, 2),
    (0x485, 3), (0x488, 3), (0x48b, 6), (0x491, 3), (0x494, 4), (0x498, 2), (0x49a, 6), (0x4a0, 5),
    (0x4a5, 6), (0x4ab, 5), (0x4b0, 6), (0x4b6, 3), (0x4b9, 3), (0x4bc, 3), (0x4bf, 5), (0x4c4, 5),
    (0x4c9, 4), (0x4cd, 7), (0x4d4, 6), (0x4da, 4), (0x4de, 4), (0x4e2, 8), (0x4ea, 2), (0x4ec, 5),
    (0x4f1, 4), (0x4f5, 3), (0x4f8, 3), (0x4fb, 6), (0x501, 7), (0x508, 4), (0x50c, 3), (0x50f, 2),
    (0x511, 8), (0x519, 4), (0x51d, 5), (0x522, 4), (0x526, 8), (0x52e, 2), (0x530, 6), (0x536, 8),
    (0x53e, 4), (0x542, 4), (0x546, 5), (0x54b, 8), (0x553, 4), (0x557, 4), (0x55b, 5), (0x560, 3),
    (0x563, 3), (0x566, 2), (0x568, 6), (0x56e, 2), (0x570, 6), (0x576, 3), (0x579, 8), (0x581, 4),
    (0x585, 2), (0x587, 3), (0x58a, 5), (0x58f, 11), (0x59a, 6), (0x5a0, 4), (0x5a4, 7), (0x5ab, 6),
    (0x5b1, 4), (0x5b5, 4), (0x5b9, 3), (0x5bc, 3), (0x5bf, 3), (0x5c2, 2), (0x5c4, 3), (0x5c7, 2),
    (0x5c9, 8), (0x5d1, 4), (0x5d5, 2), (0x5d7, 4), (0x5db, 4), (0x5df, 4), (0x5e3, 7), (0x5ea, 3),
    (0x5ed, 5), (0x5f2, 5), (0x5f7, 3), (0x5fa, 6), (0x600, 4), (0x604, 3), (0x607, 5), (0x60c, 8),
    (0x614, 3), (0x617, 2), (0x619, 8), (0x621, 3), (0x624, 2), (0x626, 8), (0x62e, 3), (0x631, 5),
    (0x636, 8), (0x63e, 4), (0x642, 5), (0x647, 5), (0x64c, 6), (0x652, 4), (0x656, 3), (0x659, 5),
    (0x65e, 5), (0x663, 6), (0x669, 4), (0x66d, 3), (0x670, 3), (0x673, 6), (0x679, 7), (0x680, 4),
    (0x684, 3), (0x687, 2), (0x689, 4), (0x68d, 3), (0x690, 5), (0x695, 4), (0x699, 4), (0x69d, 5),
    (0x6a2, 3), (0x6a5, 5), (0x6aa, 5), (0x6af, 3), (0x6b2, 5), (0x6b7, 2), (0x6b9, 6), (0x6bf, 5),
    (0x6c4, 4), (0x6c8, 3), (0x6cb, 3), (0x6ce, 2), (0x6d0, 5), (0x6d5, 5), (0x6da, 5), (0x6df, 5),
    (0x6e4, 5), (0x6e9, 5), (0x6ee, 2), (0x6f0, 5), (0x6f5, 5), (0x6fa, 5), (0x6ff, 6), (0x705, 5),
    (0x70a, 3), (0x70d, 6), (0x713, 3), (0x716, 5), (0x71b, 6), (0x721, 5), (0x726, 8), (0x72e, 5),
    (0x733, 5), (0x738, 9), (0x741, 2), (0x743, 5), (0x748, 2), (0x74a, 4), (0x74e, 2), (0x750, 5),
    (0x755, 5), (0x75a, 4), (0x75e, 5), (0x763, 4), (0x767, 5), (0x76c, 4), (0x770, 3), (0x773, 2),
    (0x775, 3), (0x778, 2), (0x77a, 3), (0x77d, 5), (0x782, 4), (0x786, 5), (0x78b, 2), (0x78d, 2),
    (0x78f, 5), (0x794, 4), (0x798, 3), (0x79b, 4), (0x79f, 2), (0x7a1, 2), (0x7a3, 5), (0x7a8, 4),
    (0x7ac, 3), (0x7af, 7), (0x7b6, 2), (0x7b8, 2), (0x7ba, 2), (0x7bc, 3), (0x7bf, 2), (0x7c1, 5),
    (0x7c6, 3), (0x7c9, 6), (0x7cf, 9), (0x7d8, 4), (0x7dc, 5), (0x7e1, 5), (0x7e6, 3), (0x7e9, 5),
    (0x7ee, 2), (0x7f0, 2), (0x7f2, 2), (0x7f4, 4), (0x7f8, 4), (0x7fc, 2), (0x7fe, 5), (0x803, 4),
    (0x807, 3), (0x80a, 4), (0x80e, 2), (0x810, 5), (0x815, 3), (0x818, 2), (0x81a, 2), (0x81c, 6),
    (0x822, 5), (0x827, 3), (0x82a, 2), (0x82c, 3), (0x82f, 2), (0x831, 2), (0x833, 9), (0x83c, 5)]

noncomputable def instrs1 : List (Nat × Nat) :=
  [(0x841, 4), (0x845, 5), (0x84a, 5), (0x84f, 3), (0x852, 6), (0x858, 5), (0x85d, 3), (0x860, 5),
    (0x865, 9), (0x86e, 5), (0x873, 4), (0x877, 7), (0x87e, 6), (0x884, 4), (0x888, 4), (0x88c, 3),
    (0x88f, 3), (0x892, 2), (0x894, 5), (0x899, 6), (0x89f, 5), (0x8a4, 4), (0x8a8, 5), (0x8ad, 3),
    (0x8b0, 5), (0x8b5, 5), (0x8ba, 5), (0x8bf, 5), (0x8c4, 4), (0x8c8, 2), (0x8ca, 4), (0x8ce, 6),
    (0x8d4, 5), (0x8d9, 3), (0x8dc, 2), (0x8de, 4), (0x8e2, 4), (0x8e6, 4), (0x8ea, 5), (0x8ef, 3),
    (0x8f2, 6), (0x8f8, 5), (0x8fd, 3), (0x900, 6), (0x906, 5), (0x90b, 5), (0x910, 5), (0x915, 8),
    (0x91d, 5), (0x922, 5), (0x927, 3), (0x92a, 2), (0x92c, 5), (0x931, 5), (0x936, 5), (0x93b, 5),
    (0x940, 8), (0x948, 5), (0x94d, 5), (0x952, 3), (0x955, 6), (0x95b, 2), (0x95d, 5), (0x962, 2),
    (0x964, 6), (0x96a, 2), (0x96c, 5), (0x971, 5), (0x976, 3), (0x979, 5), (0x97e, 5), (0x983, 5),
    (0x988, 2), (0x98a, 5), (0x98f, 3), (0x992, 5), (0x997, 5), (0x99c, 2), (0x99e, 6), (0x9a4, 3),
    (0x9a7, 5), (0x9ac, 5), (0x9b1, 5), (0x9b6, 5), (0x9bb, 5), (0x9c0, 5), (0x9c5, 3), (0x9c8, 2),
    (0x9ca, 3), (0x9cd, 2), (0x9cf, 3), (0x9d2, 4), (0x9d6, 7), (0x9dd, 2), (0x9df, 4), (0x9e3, 4),
    (0x9e7, 3), (0x9ea, 3), (0x9ed, 3), (0x9f0, 5), (0x9f5, 6), (0x9fb, 5), (0xa00, 4), (0xa04, 4),
    (0xa08, 5), (0xa0d, 2), (0xa0f, 5), (0xa14, 3), (0xa17, 5), (0xa1c, 5), (0xa21, 3), (0xa24, 5),
    (0xa29, 5), (0xa2e, 5), (0xa33, 3), (0xa36, 6), (0xa3c, 5), (0xa41, 5), (0xa46, 2), (0xa48, 3),
    (0xa4b, 5), (0xa50, 5), (0xa55, 5), (0xa5a, 2), (0xa5c, 3), (0xa5f, 5), (0xa64, 5), (0xa69, 5),
    (0xa6e, 3), (0xa71, 3), (0xa74, 5), (0xa79, 2), (0xa7b, 4), (0xa7f, 4), (0xa83, 5), (0xa88, 4),
    (0xa8c, 7), (0xa93, 2), (0xa95, 4), (0xa99, 4), (0xa9d, 3), (0xaa0, 2), (0xaa2, 4), (0xaa6, 5),
    (0xaab, 9), (0xab4, 8), (0xabc, 4), (0xac0, 2), (0xac2, 4), (0xac6, 4), (0xaca, 4), (0xace, 7),
    (0xad5, 6), (0xadb, 5), (0xae0, 6), (0xae6, 4), (0xaea, 2), (0xaec, 2), (0xaee, 5), (0xaf3, 4),
    (0xaf7, 6), (0xafd, 5), (0xb02, 3), (0xb05, 5), (0xb0a, 3), (0xb0d, 2), (0xb0f, 8), (0xb17, 6),
    (0xb1d, 6), (0xb23, 5), (0xb28, 5), (0xb2d, 4), (0xb31, 4), (0xb35, 7), (0xb3c, 5), (0xb41, 3),
    (0xb44, 5), (0xb49, 3), (0xb4c, 2), (0xb4e, 5), (0xb53, 2), (0xb55, 4), (0xb59, 7), (0xb60, 2),
    (0xb62, 4), (0xb66, 4), (0xb6a, 3), (0xb6d, 2), (0xb6f, 9), (0xb78, 3), (0xb7b, 9), (0xb84, 5),
    (0xb89, 5), (0xb8e, 6), (0xb94, 4), (0xb98, 2), (0xb9a, 6), (0xba0, 5), (0xba5, 4), (0xba9, 2),
    (0xbab, 5), (0xbb0, 3), (0xbb3, 4), (0xbb7, 4), (0xbbb, 7), (0xbc2, 3), (0xbc5, 5), (0xbca, 5),
    (0xbcf, 3), (0xbd2, 4), (0xbd6, 4), (0xbda, 7), (0xbe1, 3), (0xbe4, 2), (0xbe6, 5), (0xbeb, 3),
    (0xbee, 5), (0xbf3, 2), (0xbf5, 7), (0xbfc, 5), (0xc01, 3), (0xc04, 5), (0xc09, 3), (0xc0c, 4),
    (0xc10, 4), (0xc14, 7), (0xc1b, 6), (0xc21, 5), (0xc26, 6), (0xc2c, 4), (0xc30, 3), (0xc33, 6),
    (0xc39, 3), (0xc3c, 4), (0xc40, 4), (0xc44, 7), (0xc4b, 3), (0xc4e, 3), (0xc51, 5), (0xc56, 4),
    (0xc5a, 2), (0xc5c, 4), (0xc60, 4), (0xc64, 7), (0xc6b, 3), (0xc6e, 2), (0xc70, 4), (0xc74, 3),
    (0xc77, 4), (0xc7b, 4), (0xc7f, 7), (0xc86, 3), (0xc89, 2), (0xc8b, 4), (0xc8f, 2), (0xc91, 4),
    (0xc95, 4), (0xc99, 7), (0xca0, 3), (0xca3, 2), (0xca5, 4), (0xca9, 3), (0xcac, 4), (0xcb0, 4),
    (0xcb4, 7), (0xcbb, 3), (0xcbe, 2), (0xcc0, 4), (0xcc4, 2), (0xcc6, 3), (0xcc9, 5), (0xcce, 4),
    (0xcd2, 4), (0xcd6, 7), (0xcdd, 6), (0xce3, 5), (0xce8, 2), (0xcea, 4), (0xcee, 3), (0xcf1, 2),
    (0xcf3, 3), (0xcf6, 2), (0xcf8, 2), (0xcfa, 2), (0xcfc, 2), (0xcfe, 3), (0xd01, 5), (0xd06, 4),
    (0xd0a, 2), (0xd23, 4), (0xd27, 2), (0xd29, 4), (0xd2d, 4), (0xd31, 7), (0xd38, 2), (0xd3a, 4),
    (0xd3e, 2), (0xd57, 2), (0xd59, 3), (0xd5c, 5), (0xd61, 4), (0xd65, 4), (0xd69, 7), (0xd70, 3),
    (0xd73, 5), (0xd78, 6), (0xd7e, 5), (0xd83, 2), (0xd85, 5), (0xd8a, 3), (0xd8d, 5), (0xd92, 9),
    (0xd9b, 5), (0xda0, 3), (0xda3, 5), (0xda8, 3), (0xdab, 5), (0xdb0, 5), (0xdb5, 5), (0xdba, 2),
    (0xdbc, 5), (0xdc1, 2), (0xdc3, 7), (0xdca, 3), (0xdcd, 5), (0xdd2, 3), (0xdd5, 4), (0xdd9, 4),
    (0xddd, 7), (0xde4, 6), (0xdea, 5), (0xdef, 6), (0xdf5, 4), (0xdf9, 3), (0xdfc, 3), (0xdff, 6),
    (0xe05, 7), (0xe0c, 4), (0xe10, 3), (0xe13, 2), (0xe15, 2), (0xe17, 6), (0xe1d, 3), (0xe20, 5),
    (0xe25, 2), (0xe27, 7), (0xe2e, 2), (0xe30, 3), (0xe33, 5), (0xe38, 3), (0xe3b, 4), (0xe3f, 4),
    (0xe43, 7), (0xe4a, 6), (0xe50, 2)]

noncomputable def offsets0 : NatTable :=
  (.node 0x2 (.node 0x7 (.node 0xf (.node 0x2b (.node 0x6e (.node 0xf1 (.node 0x20d (.node 0x402
    (.node 0x83c .nil .nil) (.node 0xc91 .nil .nil)) (.node 0x631 (.node 0xa69 .nil .nil) .nil))
    (.node 0x2f5 (.node 0x50f (.node 0x962 .nil .nil) (.node 0xdba .nil .nil)) (.node 0x750
    (.node 0xb84 .nil .nil) .nil))) (.node 0x180 (.node 0x27d (.node 0x483 (.node 0x8ce .nil .nil)
    (.node 0xd06 .nil .nil)) (.node 0x6bf (.node 0xaf3 .nil .nil) .nil)) (.node 0x372 (.node 0x5ab
    (.node 0x9e3 .nil .nil) (.node 0xe3f .nil .nil)) (.node 0x7c1 (.node 0xc0c .nil .nil) .nil))))
    (.node 0xaa (.node 0x121 (.node 0x249 (.node 0x440 (.node 0x88c .nil .nil)
    (.node 0xcce .nil .nil)) (.node 0x680 (.node 0xaa6 .nil .nil) .nil)) (.node 0x334 (.node 0x560
    (.node 0x9a4 .nil .nil) (.node 0xdff .nil .nil)) (.node 0x78d (.node 0xbca .nil .nil) .nil)))
    (.node 0x1bb (.node 0x2b5 (.node 0x4c4 (.node 0x915 .nil .nil) (.node 0xd70 .nil .nil))
    (.node 0x705 (.node 0xb41 .nil .nil) .nil)) (.node 0x3bc (.node 0x5ea
    (.node 0xa24 .nil .nil) .nil) (.node 0x803 (.node 0xc56 .nil .nil) .nil))))) (.node 0x51
    (.node 0x89 (.node 0x108 (.node 0x225 (.node 0x421 (.node 0x860 .nil .nil)
    (.node 0xcb0 .nil .nil)) (.node 0x659 (.node 0xa88 .nil .nil) .nil)) (.node 0x30f (.node 0x536
    (.node 0x983 .nil .nil) (.node 0xdd9 .nil .nil)) (.node 0x773 (.node 0xba9 .nil .nil) .nil)))
    (.node 0x19e (.node 0x297 (.node 0x4a0 (.node 0x8ef .nil .nil) (.node 0xd3a .nil .nil))
    (.node 0x6df (.node 0xb17 .nil .nil) .nil)) (.node 0x39b (.node 0x5c7
    (.node 0xa04 .nil .nil) .nil) (.node 0x7e9 (.node 0xc33 .nil .nil) .nil)))) (.node 0xce
    (.node 0x158 (.node 0x266 (.node 0x45f (.node 0x8ad .nil .nil) (.node 0xcf1 .nil .nil))
    (.node 0x69d (.node 0xace .nil .nil) .nil)) (.node 0x350 (.node 0x581 (.node 0x9c8 .nil .nil)
    (.node 0xe20 .nil .nil)) (.node 0x7a8 (.node 0xbeb .nil .nil) .nil))) (.node 0x1dc
    (.node 0x2d5 (.node 0x4ec (.node 0x93b .nil .nil) (.node 0xd92 .nil .nil)) (.node 0x72e
    (.node 0xb60 .nil .nil) .nil)) (.node 0x3db (.node 0x60c (.node 0xa48 .nil .nil) .nil)
    (.node 0x81c (.node 0xc74 .nil .nil) .nil)))))) (.node 0x20 (.node 0x3f (.node 0x7d
    (.node 0x102 (.node 0x21b (.node 0x40f (.node 0x84f .nil .nil) (.node 0xca3 .nil .nil))
    (.node 0x647 (.node 0xa79 .nil .nil) .nil)) (.node 0x306 (.node 0x522 (.node 0x971 .nil .nil)
    (.node 0xdca .nil .nil)) (.node 0x763 (.node 0xb98 .nil .nil) .nil))) (.node 0x191
    (.node 0x288 (.node 0x491 (.node 0x8de .nil .nil) (.node 0xd29 .nil .nil)) (.node 0x6ce
    (.node 0xb05 .nil .nil) .nil)) (.node 0x387 (.node 0x5bc (.node 0x9f0 .nil .nil) .nil)
    (.node 0x7d8 (.node 0xc21 .nil .nil) .nil)))) (.node 0xbd (.node 0x14e (.node 0x25a
    (.node 0x451 (.node 0x899 .nil .nil) (.node 0xce3 .nil .nil)) (.node 0x68d
    (.node 0xac0 .nil .nil) .nil)) (.node 0x344 (.node 0x56e (.node 0x9b6 .nil .nil)
    (.node 0xe13 .nil .nil)) (.node 0x79b (.node 0xbda .nil .nil) .nil))) (.node 0x1cd
    (.node 0x2c9 (.node 0x4da (.node 0x92a .nil .nil) (.node 0xd83 .nil .nil)) (.node 0x716
    (.node 0xb4e .nil .nil) .nil)) (.node 0x3c8 (.node 0x5fa (.node 0xa36 .nil .nil) .nil)
    (.node 0x810 (.node 0xc64 .nil .nil) .nil))))) (.node 0x63 (.node 0x99 (.node 0x110
    (.node 0x236 (.node 0x431 (.node 0x877 .nil .nil) (.node 0xcc0 .nil .nil)) (.node 0x66d
    (.node 0xa99 .nil .nil) .nil)) (.node 0x320 (.node 0x54b (.node 0x992 .nil .nil)
    (.node 0xdef .nil .nil)) (.node 0x77d (.node 0xbb7 .nil .nil) .nil))) (.node 0x1ad
    (.node 0x2ac (.node 0x4b6 (.node 0x900 .nil .nil) (.node 0xd5c .nil .nil)) (.node 0x6f0
    (.node 0xb2d .nil .nil) .nil)) (.node 0x3a9 (.node 0x5d7 (.node 0xa14 .nil .nil) .nil)
    (.node 0x7f4 (.node 0xc44 .nil .nil) .nil)))) (.node 0xe0 (.node 0x162 (.node 0x274
    (.node 0x46d (.node 0x8bf .nil .nil) (.node 0xcfa .nil .nil)) (.node 0x6af
    (.node 0xae6 .nil .nil) .nil)) (.node 0x35e (.node 0x58f (.node 0x9d2 .nil .nil)
    (.node 0xe30 .nil .nil)) (.node 0x7b8 (.node 0xbfc .nil .nil) .nil))) (.node 0x1eb
    (.node 0x2e9 (.node 0x4fb (.node 0x952 .nil .nil) (.node 0xda8 .nil .nil)) (.node 0x743
    (.node 0xb6d .nil .nil) .nil)) (.node 0x3ef (.node 0x621 (.node 0xa5a .nil .nil) .nil)
    (.node 0x82c (.node 0xc86 .nil .nil) .nil))))))) (.node 0xb (.node 0x13 (.node 0x35
    (.node 0x74 (.node 0xf9 (.node 0x215 (.node 0x409 (.node 0x845 .nil .nil)
    (.node 0xc99 .nil .nil)) (.node 0x63e (.node 0xa71 .nil .nil) .nil)) (.node 0x2fc (.node 0x519
    (.node 0x96a .nil .nil) (.node 0xdc1 .nil .nil)) (.node 0x75a (.node 0xb8e .nil .nil) .nil)))
    (.node 0x18b (.node 0x282 (.node 0x488 (.node 0x8d9 .nil .nil) (.node 0xd23 .nil .nil))
    (.node 0x6c8 (.node 0xafd .nil .nil) .nil)) (.node 0x380 (.node 0x5b5 (.node 0x9ea .nil .nil)
    (.node 0xe4a .nil .nil)) (.node 0x7c9 (.node 0xc14 .nil .nil) .nil)))) (.node 0xb4
    (.node 0x146 (.node 0x250 (.node 0x446 (.node 0x892 .nil .nil) (.node 0xcd6 .nil .nil))
    (.node 0x687 (.node 0xab4 .nil .nil) .nil)) (.node 0x33c (.node 0x566 (.node 0x9ac .nil .nil)
    (.node 0xe0c .nil .nil)) (.node 0x794 (.node 0xbd2 .nil .nil) .nil))) (.node 0x1c6
    (.node 0x2c0 (.node 0x4cd (.node 0x922 .nil .nil) (.node 0xd78 .nil .nil)) (.node 0x70d
    (.node 0xb49 .nil .nil) .nil)) (.node 0x3c0 (.node 0x5f2 (.node 0xa2e .nil .nil) .nil)
    (.node 0x80a (.node 0xc5c .nil .nil) .nil))))) (.node 0x5a (.node 0x91 (.node 0x10c
    (.node 0x22e (.node 0x42c (.node 0x86e .nil .nil) (.node 0xcbb .nil .nil)) (.node 0x663
    (.node 0xa93 .nil .nil) .nil)) (.node 0x317 (.node 0x542 (.node 0x98a .nil .nil)
    (.node 0xde4 .nil .nil)) (.node 0x778 (.node 0xbb0 .nil .nil) .nil))) (.node 0x1a3
    (.node 0x29f (.node 0x4ab (.node 0x8f8 .nil .nil) (.node 0xd57 .nil .nil)) (.node 0x6e9
    (.node 0xb23 .nil .nil) .nil)) (.node 0x3a2 (.node 0x5d1 (.node 0xa0d .nil .nil) .nil)
    (.node 0x7f0 (.node 0xc3c .nil .nil) .nil)))) (.node 0xd6 (.node 0x15d (.node 0x26c
    (.node 0x464 (.node 0x8b5 .nil .nil) (.node 0xcf6 .nil .nil)) (.node 0x6a5
    (.node 0xadb .nil .nil) .nil)) (.node 0x356 (.node 0x587 (.node 0x9cd .nil .nil)
    (.node 0xe27 .nil .nil)) (.node 0x7af (.node 0xbf3 .nil .nil) .nil))) (.node 0x1e3
    (.node 0x2e0 (.node 0x4f5 (.node 0x948 .nil .nil) (.node 0xda0 .nil .nil)) (.node 0x738
    (.node 0xb66 .nil .nil) .nil)) (.node 0x3e8 (.node 0x617 (.node 0xa50 .nil .nil) .nil)
    (.node 0x827 (.node 0xc7b .nil .nil) .nil)))))) (.node 0x24 (.node 0x4a (.node 0x85
    (.node 0x104 (.node 0x220 (.node 0x417 (.node 0x858 .nil .nil) (.node 0xca9 .nil .nil))
    (.node 0x652 (.node 0xa7f .nil .nil) .nil)) (.node 0x30a (.node 0x52e (.node 0x979 .nil .nil)
    (.node 0xdd2 .nil .nil)) (.node 0x76c (.node 0xba0 .nil .nil) .nil))) (.node 0x198
    (.node 0x290 (.node 0x498 (.node 0x8e6 .nil .nil) (.node 0xd31 .nil .nil)) (.node 0x6d5
    (.node 0xb0d .nil .nil) .nil)) (.node 0x393 (.node 0x5c2 (.node 0x9fb .nil .nil) .nil)
    (.node 0x7e1 (.node 0xc2c .nil .nil) .nil)))) (.node 0xc7 (.node 0x153 (.node 0x261
    (.node 0x457 (.node 0x8a4 .nil .nil) (.node 0xcea .nil .nil)) (.node 0x695
    (.node 0xac6 .nil .nil) .nil)) (.node 0x34b (.node 0x576 (.node 0x9c0 .nil .nil)
    (.node 0xe17 .nil .nil)) (.node 0x7a1 (.node 0xbe4 .nil .nil) .nil))) (.node 0x1d5
    (.node 0x2cd (.node 0x4e2 (.node 0x931 .nil .nil) (.node 0xd8a .nil .nil)) (.node 0x721
    (.node 0xb55 .nil .nil) .nil)) (.node 0x3d0 (.node 0x604 (.node 0xa41 .nil .nil) .nil)
    (.node 0x818 (.node 0xc6e .nil .nil) .nil))))) (.node 0x6a (.node 0xa1 (.node 0x11a
    (.node 0x240 (.node 0x43a (.node 0x884 .nil .nil) (.node 0xcc6 .nil .nil)) (.node 0x673
    (.node 0xaa0 .nil .nil) .nil)) (.node 0x328 (.node 0x557 (.node 0x99c .nil .nil)
    (.node 0xdf9 .nil .nil)) (.node 0x786 (.node 0xbc2 .nil .nil) .nil))) (.node 0x1b3
    (.node 0x2b0 (.node 0x4bc (.node 0x90b .nil .nil) (.node 0xd65 .nil .nil)) (.node 0x6fa
    (.node 0xb35 .nil .nil) .nil)) (.node 0x3b3 (.node 0x5df (.node 0xa1c .nil .nil) .nil)
    (.node 0x7fc (.node 0xc4e .nil .nil) .nil)))) (.node 0xe7 (.node 0x172 (.node 0x278
    (.node 0x477 (.node 0x8c8 .nil .nil) (.node 0xcfe .nil .nil)) (.node 0x6b7
    (.node 0xaec .nil .nil) .nil)) (.node 0x368 (.node 0x5a0 (.node 0x9dd .nil .nil)
    (.node 0xe38 .nil .nil)) (.node 0x7bc (.node 0xc04 .nil .nil) .nil))) (.node 0x204
    (.node 0x2f0 (.node 0x508 (.node 0x95b .nil .nil) (.node 0xdb0 .nil .nil)) (.node 0x74a
    (.node 0xb78 .nil .nil) .nil)) (.node 0x3f7 (.node 0x626 (.node 0xa5f .nil .nil) .nil)
    (.node 0x831 (.node 0xc8b .nil .nil) .nil))))))))

noncomputable def offsets1 : NatTable :=
  (.node 0x5 (.node 0x9 (.node 0x10 (.node 0x33 (.node 0x71 (.node 0xf3 (.node 0x211 (.node 0x407
    (.node 0x841 .nil .nil) (.node 0xc95 .nil .nil)) (.node 0x636 (.node 0xa6e .nil .nil) .nil))
    (.node 0x2f9 (.node 0x511 (.node 0x964 .nil .nil) (.node 0xdbc .nil .nil)) (.node 0x755
    (.node 0xb89 .nil .nil) .nil))) (.node 0x184 (.node 0x27f (.node 0x485 (.node 0x8d4 .nil .nil)
    (.node 0xd0a .nil .nil)) (.node 0x6c4 (.node 0xaf7 .nil .nil) .nil)) (.node 0x377 (.node 0x5b1
    (.node 0x9e7 .nil .nil) (.node 0xe43 .nil .nil)) (.node 0x7c6 (.node 0xc10 .nil .nil) .nil))))
    (.node 0xb1 (.node 0x140 (.node 0x24d (.node 0x443 (.node 0x88f .nil .nil)
    (.node 0xcd2 .nil .nil)) (.node 0x684 (.node 0xaab .nil .nil) .nil)) (.node 0x336 (.node 0x563
    (.node 0x9a7 .nil .nil) (.node 0xe05 .nil .nil)) (.node 0x78f (.node 0xbcf .nil .nil) .nil)))
    (.node 0x1bf (.node 0x2ba (.node 0x4c9 (.node 0x91d .nil .nil) (.node 0xd73 .nil .nil))
    (.node 0x70a (.node 0xb44 .nil .nil) .nil)) (.node 0x3be (.node 0x5ed
    (.node 0xa29 .nil .nil) .nil) (.node 0x807 (.node 0xc5a .nil .nil) .nil))))) (.node 0x56
    (.node 0x8f (.node 0x10a (.node 0x22b (.node 0x424 (.node 0x865 .nil .nil)
    (.node 0xcb4 .nil .nil)) (.node 0x65e (.node 0xa8c .nil .nil) .nil)) (.node 0x315 (.node 0x53e
    (.node 0x988 .nil .nil) (.node 0xddd .nil .nil)) (.node 0x775 (.node 0xbab .nil .nil) .nil)))
    (.node 0x1a0 (.node 0x299 (.node 0x4a5 (.node 0x8f2 .nil .nil) (.node 0xd3e .nil .nil))
    (.node 0x6e4 (.node 0xb1d .nil .nil) .nil)) (.node 0x39e (.node 0x5c9
    (.node 0xa08 .nil .nil) .nil) (.node 0x7ee (.node 0xc39 .nil .nil) .nil)))) (.node 0xd0
    (.node 0x15b (.node 0x269 (.node 0x462 (.node 0x8b0 .nil .nil) (.node 0xcf3 .nil .nil))
    (.node 0x6a2 (.node 0xad5 .nil .nil) .nil)) (.node 0x352 (.node 0x585 (.node 0x9ca .nil .nil)
    (.node 0xe25 .nil .nil)) (.node 0x7ac (.node 0xbee .nil .nil) .nil))) (.node 0x1e1
    (.node 0x2d9 (.node 0x4f1 (.node 0x940 .nil .nil) (.node 0xd9b .nil .nil)) (.node 0x733
    (.node 0xb62 .nil .nil) .nil)) (.node 0x3e3 (.node 0x614 (.node 0xa4b .nil .nil) .nil)
    (.node 0x822 (.node 0xc77 .nil .nil) .nil)))))) (.node 0x22 (.node 0x44 (.node 0x7f
    (.node 0x103 (.node 0x21e (.node 0x415 (.node 0x852 .nil .nil) (.node 0xca5 .nil .nil))
    (.node 0x64c (.node 0xa7b .nil .nil) .nil)) (.node 0x308 (.node 0x526 (.node 0x976 .nil .nil)
    (.node 0xdcd .nil .nil)) (.node 0x767 (.node 0xb9a .nil .nil) .nil))) (.node 0x195
    (.node 0x28b (.node 0x494 (.node 0x8e2 .nil .nil) (.node 0xd2d .nil .nil)) (.node 0x6d0
    (.node 0xb0a .nil .nil) .nil)) (.node 0x390 (.node 0x5bf (.node 0x9f5 .nil .nil) .nil)
    (.node 0x7dc (.node 0xc26 .nil .nil) .nil)))) (.node 0xc3 (.node 0x150 (.node 0x25f
    (.node 0x454 (.node 0x89f .nil .nil) (.node 0xce8 .nil .nil)) (.node 0x690
    (.node 0xac2 .nil .nil) .nil)) (.node 0x346 (.node 0x570 (.node 0x9bb .nil .nil)
    (.node 0xe15 .nil .nil)) (.node 0x79f (.node 0xbe1 .nil .nil) .nil))) (.node 0x1d2
    (.node 0x2cb (.node 0x4de (.node 0x92c .nil .nil) (.node 0xd85 .nil .nil)) (.node 0x71b
    (.node 0xb53 .nil .nil) .nil)) (.node 0x3ca (.node 0x600 (.node 0xa3c .nil .nil) .nil)
    (.node 0x815 (.node 0xc6b .nil .nil) .nil))))) (.node 0x65 (.node 0x9c (.node 0x115
    (.node 0x23b (.node 0x434 (.node 0x87e .nil .nil) (.node 0xcc4 .nil .nil)) (.node 0x670
    (.node 0xa9d .nil .nil) .nil)) (.node 0x325 (.node 0x553 (.node 0x997 .nil .nil)
    (.node 0xdf5 .nil .nil)) (.node 0x782 (.node 0xbbb .nil .nil) .nil))) (.node 0x1b1
    (.node 0x2ae (.node 0x4b9 (.node 0x906 .nil .nil) (.node 0xd61 .nil .nil)) (.node 0x6f5
    (.node 0xb31 .nil .nil) .nil)) (.node 0x3ab (.node 0x5db (.node 0xa17 .nil .nil) .nil)
    (.node 0x7f8 (.node 0xc4b .nil .nil) .nil)))) (.node 0xe5 (.node 0x167 (.node 0x276
    (.node 0x471 (.node 0x8c4 .nil .nil) (.node 0xcfc .nil .nil)) (.node 0x6b2
    (.node 0xaea .nil .nil) .nil)) (.node 0x363 (.node 0x59a (.node 0x9d6 .nil .nil)
    (.node 0xe33 .nil .nil)) (.node 0x7ba (.node 0xc01 .nil .nil) .nil))) (.node 0x200
    (.node 0x2ed (.node 0x501 (.node 0x955 .nil .nil) (.node 0xdab .nil .nil)) (.node 0x748
    (.node 0xb6f .nil .nil) .nil)) (.node 0x3f1 (.node 0x624 (.node 0xa5c .nil .nil) .nil)
    (.node 0x82f (.node 0xc89 .nil .nil) .nil))))))) (.node 0xe (.node 0x1a (.node 0x3a
    (.node 0x77 (.node 0x100 (.node 0x218 (.node 0x40c (.node 0x84a .nil .nil)
    (.node 0xca0 .nil .nil)) (.node 0x642 (.node 0xa74 .nil .nil) .nil)) (.node 0x2fe (.node 0x51d
    (.node 0x96c .nil .nil) (.node 0xdc3 .nil .nil)) (.node 0x75e (.node 0xb94 .nil .nil) .nil)))
    (.node 0x18d (.node 0x286 (.node 0x48b (.node 0x8dc .nil .nil) (.node 0xd27 .nil .nil))
    (.node 0x6cb (.node 0xb02 .nil .nil) .nil)) (.node 0x382 (.node 0x5b9 (.node 0x9ed .nil .nil)
    (.node 0xe50 .nil .nil)) (.node 0x7cf (.node 0xc1b .nil .nil) .nil)))) (.node 0xba
    (.node 0x149 (.node 0x257 (.node 0x44c (.node 0x894 .nil .nil) (.node 0xcdd .nil .nil))
    (.node 0x689 (.node 0xabc .nil .nil) .nil)) (.node 0x33e (.node 0x568 (.node 0x9b1 .nil .nil)
    (.node 0xe10 .nil .nil)) (.node 0x798 (.node 0xbd6 .nil .nil) .nil))) (.node 0x1c9
    (.node 0x2c5 (.node 0x4d4 (.node 0x927 .nil .nil) (.node 0xd7e .nil .nil)) (.node 0x713
    (.node 0xb4c .nil .nil) .nil)) (.node 0x3c6 (.node 0x5f7 (.node 0xa33 .nil .nil) .nil)
    (.node 0x80e (.node 0xc60 .nil .nil) .nil))))) (.node 0x60 (.node 0x97 (.node 0x10d
    (.node 0x233 (.node 0x42e (.node 0x873 .nil .nil) (.node 0xcbe .nil .nil)) (.node 0x669
    (.node 0xa95 .nil .nil) .nil)) (.node 0x31d (.node 0x546 (.node 0x98f .nil .nil)
    (.node 0xdea .nil .nil)) (.node 0x77a (.node 0xbb3 .nil .nil) .nil))) (.node 0x1a5
    (.node 0x2a7 (.node 0x4b0 (.node 0x8fd .nil .nil) (.node 0xd59 .nil .nil)) (.node 0x6ee
    (.node 0xb28 .nil .nil) .nil)) (.node 0x3a7 (.node 0x5d5 (.node 0xa0f .nil .nil) .nil)
    (.node 0x7f2 (.node 0xc40 .nil .nil) .nil)))) (.node 0xde (.node 0x15f (.node 0x26e
    (.node 0x467 (.node 0x8ba .nil .nil) (.node 0xcf8 .nil .nil)) (.node 0x6aa
    (.node 0xae0 .nil .nil) .nil)) (.node 0x358 (.node 0x58a (.node 0x9cf .nil .nil)
    (.node 0xe2e .nil .nil)) (.node 0x7b6 (.node 0xbf5 .nil .nil) .nil))) (.node 0x1e6
    (.node 0x2e4 (.node 0x4f8 (.node 0x94d .nil .nil) (.node 0xda3 .nil .nil)) (.node 0x741
    (.node 0xb6a .nil .nil) .nil)) (.node 0x3eb (.node 0x619 (.node 0xa55 .nil .nil) .nil)
    (.node 0x82a (.node 0xc7f .nil .nil) .nil)))))) (.node 0x29 (.node 0x4c (.node 0x87
    (.node 0x106 (.node 0x223 (.node 0x41d (.node 0x85d .nil .nil) (.node 0xcac .nil .nil))
    (.node 0x656 (.node 0xa83 .nil .nil) .nil)) (.node 0x30d (.node 0x530 (.node 0x97e .nil .nil)
    (.node 0xdd5 .nil .nil)) (.node 0x770 (.node 0xba5 .nil .nil) .nil))) (.node 0x19b
    (.node 0x294 (.node 0x49a (.node 0x8ea .nil .nil) (.node 0xd38 .nil .nil)) (.node 0x6da
    (.node 0xb0f .nil .nil) .nil)) (.node 0x397 (.node 0x5c4 (.node 0xa00 .nil .nil) .nil)
    (.node 0x7e6 (.node 0xc30 .nil .nil) .nil)))) (.node 0xcb (.node 0x156 (.node 0x263
    (.node 0x45d (.node 0x8a8 .nil .nil) (.node 0xcee .nil .nil)) (.node 0x699
    (.node 0xaca .nil .nil) .nil)) (.node 0x34e (.node 0x579 (.node 0x9c5 .nil .nil)
    (.node 0xe1d .nil .nil)) (.node 0x7a3 (.node 0xbe6 .nil .nil) .nil))) (.node 0x1da
    (.node 0x2d1 (.node 0x4ea (.node 0x936 .nil .nil) (.node 0xd8d .nil .nil)) (.node 0x726
    (.node 0xb59 .nil .nil) .nil)) (.node 0x3d8 (.node 0x607 (.node 0xa46 .nil .nil) .nil)
    (.node 0x81a (.node 0xc70 .nil .nil) .nil))))) (.node 0x6c (.node 0xa6 (.node 0x11f
    (.node 0x245 (.node 0x43e (.node 0x888 .nil .nil) (.node 0xcc9 .nil .nil)) (.node 0x679
    (.node 0xaa2 .nil .nil) .nil)) (.node 0x32e (.node 0x55b (.node 0x99e .nil .nil)
    (.node 0xdfc .nil .nil)) (.node 0x78b (.node 0xbc5 .nil .nil) .nil))) (.node 0x1b7
    (.node 0x2b2 (.node 0x4bf (.node 0x910 .nil .nil) (.node 0xd69 .nil .nil)) (.node 0x6ff
    (.node 0xb3c .nil .nil) .nil)) (.node 0x3b7 (.node 0x5e3 (.node 0xa21 .nil .nil) .nil)
    (.node 0x7fe (.node 0xc51 .nil .nil) .nil)))) (.node 0xed (.node 0x17d (.node 0x27b
    (.node 0x47f (.node 0x8ca .nil .nil) (.node 0xd01 .nil .nil)) (.node 0x6b9
    (.node 0xaee .nil .nil) .nil)) (.node 0x36d (.node 0x5a4 (.node 0x9df .nil .nil)
    (.node 0xe3b .nil .nil)) (.node 0x7bf (.node 0xc09 .nil .nil) .nil))) (.node 0x20b
    (.node 0x2f2 (.node 0x50c (.node 0x95d .nil .nil) (.node 0xdb5 .nil .nil)) (.node 0x74e
    (.node 0xb7b .nil .nil) .nil)) (.node 0x3ff (.node 0x62e (.node 0xa64 .nil .nil) .nil)
    (.node 0x833 (.node 0xc8f .nil .nil) .nil))))))))

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1, bytes2, bytes3].flatten
  instrs := instrs0 ++ instrs1
  relocs := [⟨0x36, .plt32, "__toread", (-4)⟩, ⟨0x4d, .plt32, "__lockfile", (-4)⟩,
    ⟨0x9d, .plt32, "__shlim", (-4)⟩, ⟨0x116, .plt32, "__toread", (-4)⟩,
    ⟨0x163, .plt32, "__shlim", (-4)⟩, ⟨0x1d6, .plt32, "__shgetc", (-4)⟩,
    ⟨0x1e7, .plt32, "__shgetc", (-4)⟩, ⟨0x237, .plt32, "__shgetc", (-4)⟩,
    ⟨0x2b6, .plt32, "arg_n", (-4)⟩, ⟨0x364, .plt32, "free", (-4)⟩, ⟨0x36e, .plt32, "free", (-4)⟩,
    ⟨0x4c5, .plt32, "__shlim", (-4)⟩, ⟨0x504, .pc32, ".rodata", 6212⟩,
    ⟨0x58b, .plt32, "__shlim", (-4)⟩, ⟨0x67c, .pc32, ".rodata", 6436⟩,
    ⟨0x6a6, .plt32, "__shgetc", (-4)⟩, ⟨0x6b3, .plt32, "__shgetc", (-4)⟩,
    ⟨0x6e0, .plt32, "memset", (-4)⟩, ⟨0x75f, .plt32, "memset", (-4)⟩,
    ⟨0x8bb, .plt32, "mbrtowc", (-4)⟩, ⟨0x923, .plt32, "realloc", (-4)⟩,
    ⟨0x949, .plt32, "malloc", (-4)⟩, ⟨0x97f, .plt32, "__shgetc", (-4)⟩,
    ⟨0x998, .plt32, "mbsinit", (-4)⟩, ⟨0x9bc, .plt32, "malloc", (-4)⟩,
    ⟨0xa2a, .plt32, "realloc", (-4)⟩, ⟨0xa51, .plt32, "__shgetc", (-4)⟩,
    ⟨0xa65, .plt32, "__shgetc", (-4)⟩, ⟨0xb45, .plt32, "__shgetc", (-4)⟩,
    ⟨0xc05, .plt32, "__intscan", (-4)⟩, ⟨0xcca, .plt32, "__floatscan", (-4)⟩,
    ⟨0xdac, .plt32, "__unlockfile", (-4)⟩, ⟨0xdce, .plt32, "__intscan", (-4)⟩,
    ⟨0xe08, .pc32, ".rodata", 6460⟩, ⟨0xe34, .plt32, "__intscan", (-4)⟩]
  links := []
  offsets := (.node 0x0 offsets0 offsets1)
  firsts := (.node 0x0 (.node 0xd (.node 0x11 (.node 0x17 (.node 0x2d (.node 0x5f (.node 0xb5
    (.node 0x171 (.node 0x30b .nil .nil) .nil) (.node 0x234 .nil .nil)) (.node 0x117 (.node 0x1ca
    (.node 0x362 .nil .nil) .nil) (.node 0x291 .nil .nil))) (.node 0x82 (.node 0xea (.node 0x19d
    (.node 0x333 .nil .nil) .nil) (.node 0x25e .nil .nil)) (.node 0x143 (.node 0x1fb .nil .nil)
    (.node 0x2c0 .nil .nil)))) (.node 0x41 (.node 0x74 (.node 0xd1 (.node 0x188
    (.node 0x31f .nil .nil) .nil) (.node 0x24a .nil .nil)) (.node 0x12b (.node 0x1e5 .nil .nil)
    (.node 0x2a6 .nil .nil))) (.node 0x9a (.node 0xfd (.node 0x1b2 (.node 0x345 .nil .nil) .nil)
    (.node 0x27c .nil .nil)) (.node 0x15b (.node 0x21b .nil .nil) (.node 0x2e3 .nil .nil)))))
    (.node 0x23 (.node 0x39 (.node 0x6a (.node 0xc5 (.node 0x17d (.node 0x318 .nil .nil) .nil)
    (.node 0x23f .nil .nil)) (.node 0x11f (.node 0x1db .nil .nil) (.node 0x29b .nil .nil)))
    (.node 0x8c (.node 0xf2 (.node 0x1a8 (.node 0x33d .nil .nil) .nil) (.node 0x271 .nil .nil))
    (.node 0x150 (.node 0x20a .nil .nil) (.node 0x2cf .nil .nil)))) (.node 0x50 (.node 0x7b
    (.node 0xdb (.node 0x195 (.node 0x32a .nil .nil) .nil) (.node 0x255 .nil .nil)) (.node 0x137
    (.node 0x1f0 .nil .nil) (.node 0x2b1 .nil .nil))) (.node 0xa6 (.node 0x10a (.node 0x1bd
    (.node 0x354 .nil .nil) .nil) (.node 0x287 .nil .nil)) (.node 0x166 (.node 0x226 .nil .nil)
    (.node 0x2ef .nil .nil)))))) (.node 0x15 (.node 0x1c (.node 0x34 (.node 0x65 (.node 0xbe
    (.node 0x177 (.node 0x313 .nil .nil) .nil) (.node 0x23a .nil .nil)) (.node 0x11b
    (.node 0x1cf .nil .nil) (.node 0x296 .nil .nil))) (.node 0x87 (.node 0xef (.node 0x1a0
    (.node 0x339 .nil .nil) .nil) (.node 0x265 .nil .nil)) (.node 0x14b (.node 0x200 .nil .nil)
    (.node 0x2c5 .nil .nil)))) (.node 0x4d (.node 0x77 (.node 0xd7 (.node 0x18e
    (.node 0x327 .nil .nil) .nil) (.node 0x24f .nil .nil)) (.node 0x133 (.node 0x1eb .nil .nil)
    (.node 0x2a9 .nil .nil))) (.node 0x9f (.node 0x104 (.node 0x1b6 (.node 0x34c .nil .nil) .nil)
    (.node 0x280 .nil .nil)) (.node 0x160 (.node 0x220 .nil .nil) (.node 0x2e8 .nil .nil)))))
    (.node 0x27 (.node 0x3c (.node 0x6f (.node 0xca (.node 0x183 (.node 0x31c .nil .nil) .nil)
    (.node 0x244 .nil .nil)) (.node 0x127 (.node 0x1df .nil .nil) (.node 0x2a1 .nil .nil)))
    (.node 0x94 (.node 0xf5 (.node 0x1ad (.node 0x340 .nil .nil) .nil) (.node 0x277 .nil .nil))
    (.node 0x155 (.node 0x210 .nil .nil) (.node 0x2d9 .nil .nil)))) (.node 0x59 (.node 0x7d
    (.node 0xdf (.node 0x19a (.node 0x32f .nil .nil) .nil) (.node 0x25a .nil .nil)) (.node 0x13c
    (.node 0x1f6 .nil .nil) (.node 0x2b8 .nil .nil))) (.node 0xad (.node 0x10f (.node 0x1c3
    (.node 0x358 .nil .nil) .nil) (.node 0x28e .nil .nil)) (.node 0x16b (.node 0x22c .nil .nil)
    (.node 0x2fd .nil .nil))))))) (.node 0xf (.node 0x12 (.node 0x1a (.node 0x32 (.node 0x62
    (.node 0xb9 (.node 0x174 (.node 0x30f .nil .nil) .nil) (.node 0x237 .nil .nil)) (.node 0x119
    (.node 0x1cc .nil .nil) (.node 0x294 .nil .nil))) (.node 0x85 (.node 0xec (.node 0x19f
    (.node 0x337 .nil .nil) .nil) (.node 0x261 .nil .nil)) (.node 0x147 (.node 0x1fe .nil .nil)
    (.node 0x2c2 .nil .nil)))) (.node 0x4a (.node 0x76 (.node 0xd3 (.node 0x18a
    (.node 0x321 .nil .nil) .nil) (.node 0x24d .nil .nil)) (.node 0x130 (.node 0x1e9 .nil .nil)
    (.node 0x2a7 .nil .nil))) (.node 0x9c (.node 0x100 (.node 0x1b5 (.node 0x34a .nil .nil) .nil)
    (.node 0x27f .nil .nil)) (.node 0x15d (.node 0x21e .nil .nil) (.node 0x2e5 .nil .nil)))))
    (.node 0x25 (.node 0x3b (.node 0x6d (.node 0xc8 (.node 0x17e (.node 0x31a .nil .nil) .nil)
    (.node 0x241 .nil .nil)) (.node 0x123 (.node 0x1dd .nil .nil) (.node 0x29e .nil .nil)))
    (.node 0x8e (.node 0xf3 (.node 0x1ab (.node 0x33e .nil .nil) .nil) (.node 0x274 .nil .nil))
    (.node 0x153 (.node 0x20d .nil .nil) (.node 0x2d6 .nil .nil)))) (.node 0x57 (.node 0x7c
    (.node 0xdd (.node 0x198 (.node 0x32c .nil .nil) .nil) (.node 0x258 .nil .nil)) (.node 0x138
    (.node 0x1f4 .nil .nil) (.node 0x2b5 .nil .nil))) (.node 0xa8 (.node 0x10d (.node 0x1bf
    (.node 0x356 .nil .nil) .nil) (.node 0x28a .nil .nil)) (.node 0x168 (.node 0x229 .nil .nil)
    (.node 0x2f6 .nil .nil)))))) (.node 0x16 (.node 0x1f (.node 0x37 (.node 0x68 (.node 0xc2
    (.node 0x17a (.node 0x315 .nil .nil) .nil) (.node 0x23d .nil .nil)) (.node 0x11d
    (.node 0x1d5 .nil .nil) (.node 0x299 .nil .nil))) (.node 0x8a (.node 0xf0 (.node 0x1a4
    (.node 0x33b .nil .nil) .nil) (.node 0x26a .nil .nil)) (.node 0x14f (.node 0x205 .nil .nil)
    (.node 0x2c8 .nil .nil)))) (.node 0x4f (.node 0x79 (.node 0xd8 (.node 0x192
    (.node 0x329 .nil .nil) .nil) (.node 0x253 .nil .nil)) (.node 0x135 (.node 0x1ee .nil .nil)
    (.node 0x2af .nil .nil))) (.node 0xa3 (.node 0x106 (.node 0x1bb (.node 0x350 .nil .nil) .nil)
    (.node 0x284 .nil .nil)) (.node 0x163 (.node 0x223 .nil .nil) (.node 0x2ed .nil .nil)))))
    (.node 0x2a (.node 0x3e (.node 0x72 (.node 0xcf (.node 0x185 (.node 0x31d .nil .nil) .nil)
    (.node 0x247 .nil .nil)) (.node 0x129 (.node 0x1e2 .nil .nil) (.node 0x2a3 .nil .nil)))
    (.node 0x96 (.node 0xf9 (.node 0x1af (.node 0x341 .nil .nil) .nil) (.node 0x27a .nil .nil))
    (.node 0x158 (.node 0x214 .nil .nil) (.node 0x2de .nil .nil)))) (.node 0x5c (.node 0x7f
    (.node 0xe0 (.node 0x19b (.node 0x332 .nil .nil) .nil) (.node 0x25b .nil .nil)) (.node 0x140
    (.node 0x1f8 .nil .nil) (.node 0x2bc .nil .nil))) (.node 0xb0 (.node 0x112 (.node 0x1c8
    (.node 0x35d .nil .nil) .nil) (.node 0x290 .nil .nil)) (.node 0x16d (.node 0x232 .nil .nil)
    (.node 0x304 .nil .nil))))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 1] (.node [3] (.node [2, 1, 1]
    (.node [2, 2, 2, 2, 1] (.node [2, 2, 1] (.node [2, 2, 1, 0] (.node [2, 2, 1]
    (.node [2, 2, 2, 3] .nil .nil) .nil) (.node [1, 2, 0] .nil .nil)) (.node [2, 1] (.node [2, 0]
    (.node [0] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil))) (.node [2, 3, 1] (.node [3, 1]
    (.node [2, 1] (.node [2, 2, 2, 0] .nil .nil) .nil) (.node [2, 1, 2] .nil .nil))
    (.node [2, 1, 2, 1] (.node [2, 2, 0] .nil .nil) (.node [2, 1] .nil .nil))))
    (.node [2, 2, 3, 3, 3, 3, 3, 3, 3] (.node [2, 3] (.node [2, 1] (.node [2, 1]
    (.node [1, 1] .nil .nil) .nil) (.node [2, 1, 3] .nil .nil)) (.node [2, 2, 2, 1, 3]
    (.node [2, 2, 2, 1] .nil .nil) (.node [1] .nil .nil))) (.node [2, 1] (.node [1, 2, 0]
    (.node [2, 2, 1] (.node [2, 2, 2, 3, 1] .nil .nil) .nil) (.node [2, 1, 3] .nil .nil))
    (.node [1, 1] (.node [2, 2, 1] .nil .nil) (.node [2, 1] .nil .nil))))) (.node [2, 1]
    (.node [2, 1] (.node [2, 2, 1] (.node [2, 3, 1] (.node [1] (.node [2, 1] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 2, 2, 1] (.node [2, 1] .nil .nil)
    (.node [2, 2, 1] .nil .nil))) (.node [2, 0] (.node [1] (.node [2, 1, 1]
    (.node [0] .nil .nil) .nil) (.node [1, 2, 1] .nil .nil)) (.node [2, 2, 1]
    (.node [2, 2, 1] .nil .nil) (.node [2, 1, 2, 2, 2, 2, 0] .nil .nil))))
    (.node [2, 2, 2, 2, 2, 3, 1] (.node [0] (.node [2, 3] (.node [2, 1, 0]
    (.node [2, 0] .nil .nil) .nil) (.node [1, 2, 1] .nil .nil)) (.node [1]
    (.node [2, 2, 2, 1] .nil .nil) (.node [2, 2, 2, 1] .nil .nil))) (.node [2, 0] (.node [2, 3, 1]
    (.node [2, 2] (.node [2, 1] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 1]
    (.node [2, 2, 1] .nil .nil) (.node [2, 1, 2, 2, 2, 2, 0] .nil .nil)))))) (.node [0]
    (.node [2, 2, 1] (.node [2, 1, 2] (.node [2, 3, 1] (.node [2, 2, 3, 1] (.node [1, 2, 0]
    (.node [2, 1] .nil .nil) .nil) (.node [1, 2, 1] .nil .nil)) (.node [2, 1]
    (.node [2, 2, 2, 2, 1, 0] .nil .nil) (.node [2, 3, 1] .nil .nil))) (.node [2, 2, 0] (.node [1]
    (.node [2, 2, 2, 1] (.node [2, 0] .nil .nil) .nil) (.node [2, 2, 1, 2, 1] .nil .nil))
    (.node [1, 2, 2, 0] (.node [2, 2, 1, 2, 1] .nil .nil) (.node [2, 2, 1] .nil .nil))))
    (.node [2, 1] (.node [2, 0] (.node [1] (.node [2, 2, 2, 2] (.node [1, 1] .nil .nil) .nil)
    (.node [2, 2, 1, 0] .nil .nil)) (.node [2, 1] (.node [1, 2, 0] .nil .nil)
    (.node [2, 1, 2, 2, 2, 0] .nil .nil))) (.node [2, 2, 2, 1] (.node [2, 1]
    (.node [1, 1, 1, 1, 0] (.node [2, 2, 3, 1] .nil .nil) .nil) (.node [2, 2, 2, 1] .nil .nil))
    (.node [2, 1, 2] (.node [2, 2, 1] .nil .nil) (.node [1, 2, 2, 2, 2] .nil .nil)))))
    (.node [2, 2, 1] (.node [2, 1] (.node [2, 2, 2] (.node [2, 2, 2, 2, 1] (.node [2, 1]
    (.node [1] .nil .nil) .nil) (.node [2, 1, 3] .nil .nil)) (.node [2, 1]
    (.node [1, 2, 1] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 1] (.node [1, 2, 1, 0]
    (.node [2, 1] (.node [2] .nil .nil) .nil) (.node [2, 1, 3] .nil .nil)) (.node [2, 1, 1]
    (.node [2, 2, 2, 1] .nil .nil) (.node [2, 2, 2, 2, 3] .nil .nil)))) (.node [2, 2, 3]
    (.node [2, 1] (.node [0] (.node [0] (.node [2, 2, 1] .nil .nil) .nil) (.node [2] .nil .nil))
    (.node [2, 2, 2, 2] (.node [2, 1] .nil .nil) (.node [2, 1, 2, 0] .nil .nil))) (.node [2, 2, 3]
    (.node [2, 3, 1] (.node [2, 1, 2, 2, 1] (.node [2, 2, 2, 2, 3] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 1] (.node [2, 2, 1, 2, 1, 3] .nil .nil)
    (.node [2, 1, 2, 2, 2, 2, 0] .nil .nil))))))) (.node [1, 0] (.node [2, 2, 1] (.node [2, 2]
    (.node [2, 1] (.node [2, 1, 2] (.node [2, 2, 2, 2, 2] (.node [2, 1, 0]
    (.node [2, 2, 2, 1] .nil .nil) .nil) (.node [2, 2, 3] .nil .nil)) (.node [3, 1]
    (.node [2, 2, 0] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 1] (.node [1, 2, 0]
    (.node [0] (.node [1, 0] .nil .nil) .nil) (.node [2, 2, 2, 1] .nil .nil)) (.node [1, 2, 2, 0]
    (.node [1, 0] .nil .nil) (.node [2, 2, 1] .nil .nil)))) (.node [2, 2, 3] (.node [0]
    (.node [2, 2, 2, 0] (.node [2, 2, 3, 1] (.node [2, 3, 2, 2, 2, 0] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 2, 1] (.node [4, 1] .nil .nil) (.node [2, 1] .nil .nil)))
    (.node [2, 3, 1] (.node [2, 2, 2, 1] (.node [0] (.node [2, 1] .nil .nil) .nil)
    (.node [2] .nil .nil)) (.node [2, 2, 1] (.node [2, 1] .nil .nil)
    (.node [2, 2, 1] .nil .nil))))) (.node [2, 1] (.node [1] (.node [2, 1] (.node [3, 1]
    (.node [4, 2, 1, 2, 0] (.node [2, 1] .nil .nil) .nil) (.node [2, 1, 0] .nil .nil))
    (.node [2, 1, 2, 1] (.node [2, 1] .nil .nil) (.node [2, 2, 1] .nil .nil)))
    (.node [2, 2, 2, 2, 2, 0] (.node [2, 1] (.node [2, 1] (.node [2, 0] .nil .nil) .nil)
    (.node [1, 2, 0] .nil .nil)) (.node [2, 1] (.node [2, 1, 2] .nil .nil)
    (.node [2, 1, 0] .nil .nil)))) (.node [2, 1] (.node [2] (.node [2, 3] (.node [2, 3]
    (.node [2, 2, 2] .nil .nil) .nil) (.node [2, 0] .nil .nil)) (.node [2, 2, 3, 1]
    (.node [2, 1] .nil .nil) (.node [2, 2, 1] .nil .nil))) (.node [2, 1, 2, 2, 0] (.node [1, 0]
    (.node [2, 2, 1, 3] (.node [2, 0] .nil .nil) .nil) (.node [2, 1, 2, 0] .nil .nil))
    (.node [2, 2, 1] (.node [2, 2, 1] .nil .nil) (.node [2, 1, 2, 2, 2, 2, 0] .nil .nil))))))
    (.node [3] (.node [2, 2, 3, 1] (.node [2, 1] (.node [2, 1] (.node [1, 2, 1] (.node [1, 2, 0]
    (.node [2, 2, 1] .nil .nil) .nil) (.node [2, 1] .nil .nil)) (.node [1, 2]
    (.node [2, 2, 2, 2, 1, 0] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 3] (.node [3, 1]
    (.node [2, 2, 2, 3] (.node [2, 3] .nil .nil) .nil) (.node [2, 2, 1, 2, 2, 1, 3] .nil .nil))
    (.node [2] (.node [2, 2, 2, 1, 1] .nil .nil) (.node [2, 1, 2, 2, 2, 2, 0] .nil .nil))))
    (.node [0] (.node [2, 3] (.node [2, 2, 1] (.node [2, 1, 0] (.node [1] .nil .nil) .nil)
    (.node [2, 3] .nil .nil)) (.node [2, 1] (.node [2, 2] .nil .nil) (.node [2, 3] .nil .nil)))
    (.node [2, 2, 1] (.node [1, 2, 1, 0] (.node [2, 1] (.node [2, 2, 2, 2] .nil .nil) .nil)
    (.node [2, 2, 1] .nil .nil)) (.node [2, 3, 1] (.node [2, 1, 2] .nil .nil)
    (.node [2, 0] .nil .nil))))) (.node [2, 2, 3] (.node [2, 2, 1] (.node [2, 0] (.node [2, 1]
    (.node [2, 1, 0] (.node [2, 0] .nil .nil) .nil) (.node [2, 2, 0] .nil .nil)) (.node [2, 1]
    (.node [1, 2, 0] .nil .nil) (.node [2, 2, 1] .nil .nil))) (.node [2, 2, 3, 1]
    (.node [2, 1, 2, 1] (.node [2, 2, 1] (.node [2, 2, 2, 3] .nil .nil) .nil)
    (.node [2, 0] .nil .nil)) (.node [2, 2, 3] (.node [2, 1, 2, 2, 2, 1, 3] .nil .nil)
    (.node [2, 2, 2, 3, 1] .nil .nil)))) (.node [1, 1, 1] (.node [2, 1, 2]
    (.node [1, 2, 2, 1, 2, 1, 2, 2, 2, 0] (.node [2, 3] (.node [0] .nil .nil) .nil)
    (.node [2, 2, 1] .nil .nil)) (.node [1, 2, 0] (.node [2, 2, 1] .nil .nil)
    (.node [1, 2, 1, 0] .nil .nil))) (.node [2, 2, 1, 2, 0] (.node [2, 2, 2, 2, 1] (.node [2, 1]
    (.node [2, 2, 2, 3, 1] .nil .nil) .nil) (.node [1] .nil .nil)) (.node [2, 2, 2, 0]
    (.node [2, 1] .nil .nil) (.node [2, 1, 2, 2, 2, 2, 0] .nil .nil))))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffdf
    (.node 0x6dff81ffc0ffba (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0bd79
    (.node 0x6dff81ffc0affe (.node 0x6dff81ffc0ff3b .nil .nil) .nil)
    (.node 0x6dff81ffc0fb7f .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0efff .nil .nil) .nil) (.node 0x6dff81ffc0fffe .nil .nil)))
    (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffe .nil .nil) .nil) (.node 0x6dff81ffc0fffb .nil .nil))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)))) (.node 0x6dff81ffc00ff6 (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0effe (.node 0x10 .nil .nil) .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff3e (.node 0x6dff81ffc0fffa .nil .nil)
    (.node 0x6dff81ffc0efff .nil .nil))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0bf3f
    (.node 0x6dff81ffc0fbfe (.node 0x6dff81ffc0fffb .nil .nil) .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff7e (.node 0x6dff81ffc0fbff .nil .nil)
    (.node 0x6dff81ffc0efff .nil .nil))))) (.node 0x6dff81ffc0ffbf (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0effe (.node 0x6dff81ffc0bfff (.node 0x6dff81ffc0ff3e
    (.node 0x90 .nil .nil) .nil) (.node 0x6dff81ffc0ff7b .nil .nil)) (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0efbe .nil .nil)))
    (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc9ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc00ff6 .nil .nil) .nil) (.node 0x6dff81ffc0ffff .nil .nil))
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7e .nil .nil)
    (.node 0x6dff81ffc0effd .nil .nil)))) (.node 0x6dff81ffc0bf3a (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0effe (.node 0x6dff81ffc0efff .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81ffc0adfd (.node 0x6dff81ffc0fffd
    (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc0ff7f .nil .nil) .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7e .nil .nil)
    (.node 0x6dff81ffc0effe .nil .nil)))))) (.node 0x6dff81ffc0dfde (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ffbf (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0bdfd
    (.node 0x6dff81ffc0bf3e (.node 0x6dff81ffc0ef7e .nil .nil) .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffa .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc9ffff
    (.node 0x6dff81ffc0ff3a (.node 0x6dff81ffc0ff7b .nil .nil) .nil)
    (.node 0x6dff81ffc0fff9 .nil .nil)) (.node 0x6dff81ffc0bffe (.node 0x6dff81ffc0ef7e .nil .nil)
    (.node 0x6dff81ffc0effe .nil .nil)))) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0bfff
    (.node 0x0 (.node 0x6dff81ffc0effb (.node 0x10 .nil .nil) .nil)
    (.node 0x6dff81ffc0f9fe .nil .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0effe .nil .nil))) (.node 0x6dff81ffc0bd7d (.node 0x6dff81ffc0bf3f
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0effd .nil .nil) .nil)
    (.node 0x6dff81ffc0fffb .nil .nil)) (.node 0x6dff81ffc0ff7b (.node 0x6dff81ffc0ff7c .nil .nil)
    (.node 0x6dff81ffc0effe .nil .nil))))) (.node 0x6dff81ffc0ffbe (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0efff (.node 0x6dff81ffc0ffbd (.node 0x6dff81ffc0effe
    (.node 0x0 .nil .nil) .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ef7f .nil .nil)))
    (.node 0x6dff81ffc0ffbb (.node 0x6dff81ffc0bf3f (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff39 .nil .nil) .nil) (.node 0x6dff81ffc0ff7f .nil .nil))
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ff7e .nil .nil)
    (.node 0x6dff81ffc0ff39 .nil .nil)))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff7b (.node 0x6dff81ffc0efff .nil .nil) .nil)
    (.node 0x6dff81ffc0fbfe .nil .nil)) (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0fffd .nil .nil)
    (.node 0x6dff81ffc0fffb .nil .nil))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0fffd
    (.node 0x6dff81ffc0ffbb (.node 0x6dff81ffc0ff39 .nil .nil) .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ff3f .nil .nil)
    (.node 0x6dff81ffc0effe .nil .nil))))))) (.node 0x6dff81ffc0dfde (.node 0x6dff81ffc0dfde
    (.node 0x6dff81ffc0dfde (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0bffc (.node 0x6dff81ffc0effe (.node 0x6dff81ffc0ef7e .nil .nil) .nil)
    (.node 0x6dff81ffc0ff7e .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ff3b .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0fffc (.node 0x6dff81ffc0fffc .nil .nil) .nil)
    (.node 0x6dff81ffc0fffb .nil .nil)) (.node 0x6dff81ffc0bffe (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0ef7f .nil .nil)))) (.node 0x6dff81ffc0ff5f (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0fffc (.node 0x6dff81ffc0effe (.node 0x6dff81ffc0effe .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0effe .nil .nil))) (.node 0x6dff81ffc0bd79 (.node 0x6dff81ffc0bffd
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0efff .nil .nil) .nil)
    (.node 0x6dff81ffc0fbfb .nil .nil)) (.node 0x6dff81ffc0ff7e (.node 0x6dff81ffc0fffd .nil .nil)
    (.node 0x6dff81ffc0effd .nil .nil))))) (.node 0x6dff81ffc0ffbf (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0efff (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff3e
    (.node 0x90 .nil .nil) .nil) (.node 0x6dff81ffc0ff7b .nil .nil)) (.node 0x6dff81ffc0fffd
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0effe .nil .nil)))
    (.node 0x6dff81ffc0bffe (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ff39 .nil .nil) .nil) (.node 0x6dff81ffc0fbfb .nil .nil))
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7b .nil .nil)
    (.node 0x6dff81ffc0effd .nil .nil)))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0effe .nil .nil) .nil)
    (.node 0x6dff81ffc0fbfe .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil))) (.node 0x6dff81ffc0bdb8 (.node 0x6dff81ffc0bf3f
    (.node 0x6dff81ffc0ff7b (.node 0x6dff81ffc0ff7f .nil .nil) .nil)
    (.node 0x6dff81ffc0fffb .nil .nil)) (.node 0x6dff81ffc0ff3e (.node 0x6dff81ffc0f77f .nil .nil)
    (.node 0x6dff81ffc0effe .nil .nil)))))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffbb
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0bfff
    (.node 0x6dff81ffc0bf3e (.node 0x6dff81ffc0ef7e .nil .nil) .nil)
    (.node 0x6dff81ffc0ff73 .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffa .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc0ff7f .nil .nil) .nil)
    (.node 0x6dff81ffc0ff3e .nil .nil)) (.node 0x6dff81ffc0bfff (.node 0x6dff81ffc0eb7e .nil .nil)
    (.node 0x6dff81ffc0ef7f .nil .nil)))) (.node 0x6dff81ffc0dfde (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0effe (.node 0x0 .nil .nil) .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffb .nil .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil))) (.node 0x6dff81ffc0bdf9 (.node 0x6dff81ffc0bf3f
    (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc0efbf .nil .nil) .nil)
    (.node 0x6dff81ffc0fffd .nil .nil)) (.node 0x6dff81ffc0ff7b (.node 0x6dff81ffc0ff7e .nil .nil)
    (.node 0x6dff81ffc0effe .nil .nil))))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0effe (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0effe
    (.node 0x6dff81ffc0efff .nil .nil) .nil) (.node 0x6dff81ffc0fb7b .nil .nil))
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0effe .nil .nil))) (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc0bf7f
    (.node 0x6dff81ffc0feff (.node 0x6dff81ffc0ff79 .nil .nil) .nil)
    (.node 0x6dff81ffc0fbfb .nil .nil)) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ff3d .nil .nil)
    (.node 0x6dff81ffc0fffb .nil .nil)))) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0bffe (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0effe .nil .nil) .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffd .nil .nil)
    (.node 0x6dff81ffc0fbfe .nil .nil))) (.node 0x6dff81ffc0bdb9 (.node 0x6dff81ffc0ffbf
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffb .nil .nil) .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc0effe .nil .nil))))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b287 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 280, RegMap.args (entryMap (live 287)) 55⟩)

@[cfg_block] noncomputable def b286 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 861) (movR64R64Effect (π.pc code 861) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 861) (fun s => s.RIP = (π.pc code 861)) (movR64R64Effect (π.pc code 861) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 862) (movR64M64Effect (π.pc code 862) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 862) (ForAllInputs (DataLoadPre (π.pc code 862) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 862) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 862) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 863) (subR64M64Effect (π.pc code 863) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[57, 15]
    (.letOp (n := 60) (.exec (π.pc code 863) (ForAllInputs (DataLoadPre (π.pc code 863) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 863) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 863) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[57, 15]
    (.letOp (n := 61) (.out (π.pc code 864) (addR64M64Effect (π.pc code 864) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[59, 15]
    (.letOp (n := 62) (.out (π.pc code 864) (addR64M64Effect (π.pc code 864) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[59, 15]
    (.letOp (n := 63) (.exec (π.pc code 864) (ForAllInputs (DataLoadPre (π.pc code 864) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 864) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 864) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[59, 15]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 74, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 287, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b285 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 856) (xorR32R32Effect (π.pc code 856) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 856) (fun s => s.RIP = (π.pc code 856)) (xorR32R32Effect (π.pc code 856) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 857) (movR64Imm32Effect (π.pc code 857) 1 0xffffffff) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 857) (fun s => s.RIP = (π.pc code 857)) (movR64Imm32Effect (π.pc code 857) 1 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 858) (xorR32R32Effect (π.pc code 858) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 858) (fun s => s.RIP = (π.pc code 858)) (xorR32R32Effect (π.pc code 858) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 859) (movR64R64Effect (π.pc code 859) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 859) (fun s => s.RIP = (π.pc code 859)) (movR64R64Effect (π.pc code 859) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 63) (.out (π.pc code 860) (callEffect (fun _ => (π.sym "__intscan")) (π.pc code 861)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 860) (ForAllInputs (DataPushPre (π.pc code 860))) (callEffect (fun _ => (π.sym "__intscan")) (π.pc code 861)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 861⟩) #v[]
    (.terminate (.call ⟨.fn "__intscan", RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 286, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b284 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 854) (orR32Imm8Effect (π.pc code 854) 3 5 0xff) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 854) (fun s => s.RIP = (π.pc code 854)) (orR32Imm8Effect (π.pc code 854) 3 5 0xff) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b283 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 852) (testR32R32Effect (π.pc code 852) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 852) (fun s => s.RIP = (π.pc code 852)) (testR32R32Effect (π.pc code 852) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 284, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b282 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 848) (leaR64Effect (π.pc code 848) 6 (.rip (π.rel32 code 33))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 848) (fun s => s.RIP = (π.pc code 848)) (leaR64Effect (π.pc code 848) 6 (.rip (π.rel32 code 33))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 849) (movsxdR64M32Effect (π.pc code 849) 4 1 (.sib 6 (some 1) 2 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 1] []) (.reg (.gpr 1))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 849) (ForAllInputs (DataLoadPre (π.pc code 849) (fun s => AddrMode.addr (.sib 6 (some 1) 2 .none) s ((π.pc code 849) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 849) 4 1 (.sib 6 (some 1) 2 .none)) (Reg.operands [.gpr 6, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 850) (addR64R64Effect (π.pc code 850) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 6] []) (.reg (.gpr 1))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 850) (fun s => s.RIP = (π.pc code 850)) (addR64R64Effect (π.pc code 850) 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 851) (jmpR64Effect 1) (EffectPart.reads (.target) [.gpr 1] []) (.target)) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 851) (ForAllInputs (DataJmpRegPre (π.pc code 851) 1)) (jmpR64Effect 1) (Reg.operands [.gpr 1] [])) #v[59]
    (.terminate (.switchBr ⟨61, by decide⟩ (VM.tableEdges π code [251, 252, 253, 254, 262] (RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63)))))))))))

@[cfg_block] noncomputable def b281 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 844) (movR32M32LowEffect (π.pc code 844) 1 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 844) (ForAllInputs (DataLoadPre (π.pc code 844) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 844) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 844) 1 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 845) (addR32Imm8Effect (π.pc code 845) 3 1 0x2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 845) (fun s => s.RIP = (π.pc code 845)) (addR32Imm8Effect (π.pc code 845) 3 1 0x2) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 846) (cmpR32Imm8Effect (π.pc code 846) 3 1 0x5) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 846) (cmpR32Imm8Effect (π.pc code 846) 3 1 0x5) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 846) (fun s => s.RIP = (π.pc code 846)) (cmpR32Imm8Effect (π.pc code 846) 3 1 0x5) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 262, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 282, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b280 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 842) (cmpMImm8Effect (π.pc code 842) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 842) (ForAllInputs (DataLoadPre (π.pc code 842) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 842) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 842) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 267, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 281, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b279 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 837) (movR64R64Effect (π.pc code 837) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 837) (fun s => s.RIP = (π.pc code 837)) (movR64R64Effect (π.pc code 837) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 838) (movR64M64Effect (π.pc code 838) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 838) (ForAllInputs (DataLoadPre (π.pc code 838) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 838) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 838) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 839) (subR64M64Effect (π.pc code 839) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[57, 15]
    (.letOp (n := 60) (.exec (π.pc code 839) (ForAllInputs (DataLoadPre (π.pc code 839) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 839) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 839) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[57, 15]
    (.letOp (n := 61) (.out (π.pc code 840) (addR64M64Effect (π.pc code 840) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[59, 15]
    (.letOp (n := 62) (.out (π.pc code 840) (addR64M64Effect (π.pc code 840) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[59, 15]
    (.letOp (n := 63) (.exec (π.pc code 840) (ForAllInputs (DataLoadPre (π.pc code 840) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 840) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 840) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[59, 15]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 74, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 280, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b278 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 833) (xorR32R32Effect (π.pc code 833) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 833) (fun s => s.RIP = (π.pc code 833)) (xorR32R32Effect (π.pc code 833) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 834) (movR64Imm32Effect (π.pc code 834) 1 0xffffffff) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 834) (fun s => s.RIP = (π.pc code 834)) (movR64Imm32Effect (π.pc code 834) 1 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 835) (movR64R64Effect (π.pc code 835) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 835) (fun s => s.RIP = (π.pc code 835)) (movR64R64Effect (π.pc code 835) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 836) (callEffect (fun _ => (π.sym "__intscan")) (π.pc code 837)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 836) (ForAllInputs (DataPushPre (π.pc code 836))) (callEffect (fun _ => (π.sym "__intscan")) (π.pc code 837)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 837⟩) #v[]
    (.terminate (.call ⟨.fn "__intscan", RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 61), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 279, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b277 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 832) (movR32Imm32Effect (π.pc code 832) 5 6 0xa) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 832) (fun s => s.RIP = (π.pc code 832)) (movR32Imm32Effect (π.pc code 832) 5 6 0xa) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 278, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b276 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 830) (movR32Imm32Effect (π.pc code 830) 5 6 0x8) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 830) (fun s => s.RIP = (π.pc code 830)) (movR32Imm32Effect (π.pc code 830) 5 6 0x8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 278, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b275 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 23, RegMap.args (entryMap (live 275)) 55⟩)

@[cfg_block] noncomputable def b274 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 827) (movR64R64Effect (π.pc code 827) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 827) (fun s => s.RIP = (π.pc code 827)) (movR64R64Effect (π.pc code 827) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 828) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 829)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 828) (ForAllInputs (DataPushPre (π.pc code 828))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 829)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 829⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 275, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b273 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 825) (orR32Imm8Effect (π.pc code 825) 3 5 0xff) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 825) (fun s => s.RIP = (π.pc code 825)) (orR32Imm8Effect (π.pc code 825) 3 5 0xff) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 196, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b272 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 823) (ForAllInputs (DataStorePre (π.pc code 823) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 823) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 823) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 72, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b271 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 819) (testR32R32Effect (π.pc code 819) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 819) (fun s => s.RIP = (π.pc code 819)) (testR32R32Effect (π.pc code 819) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.out (π.pc code 820) (movR32Imm32Effect (π.pc code 820) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 820) (fun s => s.RIP = (π.pc code 820)) (movR32Imm32Effect (π.pc code 820) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 821) (atFlags (condHolds 4) (cmovR32R32Effect (π.pc code 821) 3 5 0)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 5))) #v[5, 57, 55]
    (.letOp (n := 60) (.exec (π.pc code 821) (fun s => s.RIP = (π.pc code 821)) (atFlags (condHolds 4) (cmovR32R32Effect (π.pc code 821) 3 5 0)) (Reg.operands [.gpr 5, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[5, 57, 55]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b270 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 250, RegMap.args (entryMap (live 270)) 55⟩)

@[cfg_block] noncomputable def b269 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 815) (addR64R64Effect (π.pc code 815) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 0]
    (.letOp (n := 56) (.exec (π.pc code 815) (fun s => s.RIP = (π.pc code 815)) (addR64R64Effect (π.pc code 815) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 0]
    (.letOp (n := 57) (.out (π.pc code 816) (cmpMImm8Effect (π.pc code 816) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 816) (ForAllInputs (DataLoadPre (π.pc code 816) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 816) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 816) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 270, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b268 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 812) (movR64M64Effect (π.pc code 812) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 812) (ForAllInputs (DataLoadPre (π.pc code 812) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 812) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 812) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 813) (subR64M64Effect (π.pc code 813) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 813) (ForAllInputs (DataLoadPre (π.pc code 813) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 813) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 813) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.out (π.pc code 814) (addR64M64Effect (π.pc code 814) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[57, 15]
    (.letOp (n := 60) (.exec (π.pc code 814) (ForAllInputs (DataLoadPre (π.pc code 814) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 814) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 814) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[57, 15]
    (.terminate (.br ⟨.local 269, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b267 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 810) (addR64R64Effect (π.pc code 810) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 0]
    (.letOp (n := 56) (.exec (π.pc code 810) (fun s => s.RIP = (π.pc code 810)) (addR64R64Effect (π.pc code 810) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 0]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b266 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 809)

@[cfg_block] noncomputable def b265 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 807) (ForAllInputs (DataLoadPre (π.pc code 807) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 807) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 807) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (cutBlock (π.pc code 808))

@[cfg_block] noncomputable def b264 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 801) (movR64M64Effect (π.pc code 801) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 801) (ForAllInputs (DataLoadPre (π.pc code 801) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 801) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 801) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 802) (fstp64Effect (π.pc code 802) 2 (.base 0 .none)) (EffectPart.reads (.reg (.ftw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 0] []) (.reg (.ftw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 55]
    (.letOp (n := 58) (.out (π.pc code 802) (fstp64Effect (π.pc code 802) 2 (.base 0 .none)) (EffectPart.reads (.reg (.fsw)) [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 0] []) (.reg (.fsw))) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 55]
    (.letOp (n := 59) (.exec (π.pc code 802) (X87Guard true (ForAllInputs (DataStorePre (π.pc code 802) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 802) + BitVec.ofNat 64 2)) 8))) (fstp64Effect (π.pc code 802) 2 (.base 0 .none)) (Reg.operands [.fpr 0, .fpr 1, .fpr 2, .fpr 3, .fpr 4, .fpr 5, .fpr 6, .fpr 7, .fsw, .ftw, .fcw, .gpr 0] [])) #v[40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 55]
    (.letOp (n := 60) (.out (π.pc code 803) (movR64M64Effect (π.pc code 803) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 61) (.exec (π.pc code 803) (ForAllInputs (DataLoadPre (π.pc code 803) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 803) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 803) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 62) (.out (π.pc code 804) (subR64M64Effect (π.pc code 804) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[60, 15]
    (.letOp (n := 63) (.exec (π.pc code 804) (ForAllInputs (DataLoadPre (π.pc code 804) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 804) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 804) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[60, 15]
    (.letOp (n := 64) (.out (π.pc code 805) (addR64M64Effect (π.pc code 805) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[62, 15]
    (.letOp (n := 65) (.exec (π.pc code 805) (ForAllInputs (DataLoadPre (π.pc code 805) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 805) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 805) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[62, 15]
    (.terminate (.br ⟨.local 262, RegMap.args [(0, 64), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 58), (50, 57), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b263 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 799) (ForAllInputs (DataLoadPre (π.pc code 799) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 799) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 799) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (cutBlock (π.pc code 800))

@[cfg_block] noncomputable def b262 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 797) (addR64R64Effect (π.pc code 797) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 0]
    (.letOp (n := 56) (.exec (π.pc code 797) (fun s => s.RIP = (π.pc code 797)) (addR64R64Effect (π.pc code 797) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 0]
    (.terminate (.br ⟨.local 250, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b261 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 796)

@[cfg_block] noncomputable def b260 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 794) (testR32R32Effect (π.pc code 794) 2 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[7, 7]
    (.letOp (n := 56) (.exec (π.pc code 794) (fun s => s.RIP = (π.pc code 794)) (testR32R32Effect (π.pc code 794) 2 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 263, RegMap.args [(4, 4), (7, 7), (19, 55)] 58⟩ ⟨.local 261, RegMap.args [(4, 4), (7, 7), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b259 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 792) (cmpR32Imm8Effect (π.pc code 792) 3 7 0x2) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 792) (fun s => s.RIP = (π.pc code 792)) (cmpR32Imm8Effect (π.pc code 792) 3 7 0x2) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 265, RegMap.args [(4, 4), (7, 7), (19, 55)] 58⟩ ⟨.local 260, RegMap.args [(4, 4), (7, 7), (19, 55)] 58⟩))))

@[cfg_block] noncomputable def b258 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 789) (movR32M32LowEffect (π.pc code 789) 7 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 789) (ForAllInputs (DataLoadPre (π.pc code 789) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 789) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 789) 7 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 790) (cmpR32Imm8Effect (π.pc code 790) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 790) (fun s => s.RIP = (π.pc code 790)) (cmpR32Imm8Effect (π.pc code 790) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 264, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 259, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b257 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 787) (cmpMImm8Effect (π.pc code 787) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 787) (ForAllInputs (DataLoadPre (π.pc code 787) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 787) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 787) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 266, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 258, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b256 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 783) (movR64M64Effect (π.pc code 783) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 783) (ForAllInputs (DataLoadPre (π.pc code 783) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 783) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 783) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 784) (subR64M64Effect (π.pc code 784) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 784) (ForAllInputs (DataLoadPre (π.pc code 784) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 784) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 784) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.out (π.pc code 785) (addR64M64Effect (π.pc code 785) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[57, 15]
    (.letOp (n := 60) (.exec (π.pc code 785) (ForAllInputs (DataLoadPre (π.pc code 785) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 785) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 785) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[57, 15]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 73, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 257, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b255 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 779) (movR32M32LowEffect (π.pc code 779) 6 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 779) (ForAllInputs (DataLoadPre (π.pc code 779) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 779) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 779) 6 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 780) (xorR32R32Effect (π.pc code 780) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 780) (fun s => s.RIP = (π.pc code 780)) (xorR32R32Effect (π.pc code 780) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 781) (movR64R64Effect (π.pc code 781) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 781) (fun s => s.RIP = (π.pc code 781)) (movR64R64Effect (π.pc code 781) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 782) (callEffect (fun _ => (π.sym "__floatscan")) (π.pc code 783)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 782) (ForAllInputs (DataPushPre (π.pc code 782))) (callEffect (fun _ => (π.sym "__floatscan")) (π.pc code 783)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 783⟩) #v[]
    (.terminate (.call ⟨.fn "__floatscan", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 61), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 256, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b254 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 772) (movR64M64Effect (π.pc code 772) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 772) (ForAllInputs (DataLoadPre (π.pc code 772) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 772) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 772) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 773) (ForAllInputs (DataStorePre (π.pc code 773) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 773) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 773) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 55]
    (.letOp (n := 58) (.out (π.pc code 774) (movR64M64Effect (π.pc code 774) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 774) (ForAllInputs (DataLoadPre (π.pc code 774) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 774) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 774) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 60) (.out (π.pc code 775) (subR64M64Effect (π.pc code 775) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[58, 15]
    (.letOp (n := 61) (.exec (π.pc code 775) (ForAllInputs (DataLoadPre (π.pc code 775) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 775) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 775) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[58, 15]
    (.letOp (n := 62) (.out (π.pc code 776) (addR64M64Effect (π.pc code 776) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[60, 15]
    (.letOp (n := 63) (.exec (π.pc code 776) (ForAllInputs (DataLoadPre (π.pc code 776) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 776) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 776) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[60, 15]
    (.letOp (n := 64) (.out (π.pc code 777) (addR64R64Effect (π.pc code 777) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 62]
    (.letOp (n := 65) (.exec (π.pc code 777) (fun s => s.RIP = (π.pc code 777)) (addR64R64Effect (π.pc code 777) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 62]
    (.terminate (.br ⟨.local 250, RegMap.args [(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b253 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 765) (movR64M64Effect (π.pc code 765) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 765) (ForAllInputs (DataLoadPre (π.pc code 765) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 765) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 765) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 766) (ForAllInputs (DataStorePre (π.pc code 766) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 766) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 766) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 55]
    (.letOp (n := 58) (.out (π.pc code 767) (movR64M64Effect (π.pc code 767) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 767) (ForAllInputs (DataLoadPre (π.pc code 767) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 767) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 767) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 60) (.out (π.pc code 768) (subR64M64Effect (π.pc code 768) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[58, 15]
    (.letOp (n := 61) (.exec (π.pc code 768) (ForAllInputs (DataLoadPre (π.pc code 768) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 768) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 768) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[58, 15]
    (.letOp (n := 62) (.out (π.pc code 769) (addR64M64Effect (π.pc code 769) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[60, 15]
    (.letOp (n := 63) (.exec (π.pc code 769) (ForAllInputs (DataLoadPre (π.pc code 769) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 769) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 769) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[60, 15]
    (.letOp (n := 64) (.out (π.pc code 770) (addR64R64Effect (π.pc code 770) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 62]
    (.letOp (n := 65) (.exec (π.pc code 770) (fun s => s.RIP = (π.pc code 770)) (addR64R64Effect (π.pc code 770) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 62]
    (.terminate (.br ⟨.local 250, RegMap.args [(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b252 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 758) (movR64M64Effect (π.pc code 758) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 758) (ForAllInputs (DataLoadPre (π.pc code 758) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 758) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 758) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 759) (ForAllInputs (DataStorePre (π.pc code 759) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 759) + BitVec.ofNat 64 3)) 2)) (movM16R16Effect (π.pc code 759) 3 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 55]
    (.letOp (n := 58) (.out (π.pc code 760) (movR64M64Effect (π.pc code 760) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 760) (ForAllInputs (DataLoadPre (π.pc code 760) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 760) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 760) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 60) (.out (π.pc code 761) (subR64M64Effect (π.pc code 761) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[58, 15]
    (.letOp (n := 61) (.exec (π.pc code 761) (ForAllInputs (DataLoadPre (π.pc code 761) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 761) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 761) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[58, 15]
    (.letOp (n := 62) (.out (π.pc code 762) (addR64M64Effect (π.pc code 762) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[60, 15]
    (.letOp (n := 63) (.exec (π.pc code 762) (ForAllInputs (DataLoadPre (π.pc code 762) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 762) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 762) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[60, 15]
    (.letOp (n := 64) (.out (π.pc code 763) (addR64R64Effect (π.pc code 763) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 62]
    (.letOp (n := 65) (.exec (π.pc code 763) (fun s => s.RIP = (π.pc code 763)) (addR64R64Effect (π.pc code 763) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 62]
    (.terminate (.br ⟨.local 250, RegMap.args [(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b251 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 751) (movR64M64Effect (π.pc code 751) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 751) (ForAllInputs (DataLoadPre (π.pc code 751) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 751) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 751) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 752) (ForAllInputs (DataStorePre (π.pc code 752) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 752) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 752) 2 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 55]
    (.letOp (n := 58) (.out (π.pc code 753) (movR64M64Effect (π.pc code 753) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 753) (ForAllInputs (DataLoadPre (π.pc code 753) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 753) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 753) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 60) (.out (π.pc code 754) (subR64M64Effect (π.pc code 754) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[58, 15]
    (.letOp (n := 61) (.exec (π.pc code 754) (ForAllInputs (DataLoadPre (π.pc code 754) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 754) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 754) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[58, 15]
    (.letOp (n := 62) (.out (π.pc code 755) (addR64M64Effect (π.pc code 755) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[60, 15]
    (.letOp (n := 63) (.exec (π.pc code 755) (ForAllInputs (DataLoadPre (π.pc code 755) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 755) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 755) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[60, 15]
    (.letOp (n := 64) (.out (π.pc code 756) (addR64R64Effect (π.pc code 756) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 62]
    (.letOp (n := 65) (.exec (π.pc code 756) (fun s => s.RIP = (π.pc code 756)) (addR64R64Effect (π.pc code 756) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 62]
    (.terminate (.br ⟨.local 250, RegMap.args [(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b250 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 749) (addR32Imm8Effect (π.pc code 749) 3 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 749) (fun s => s.RIP = (π.pc code 749)) (addR32Imm8Effect (π.pc code 749) 3 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 38, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b249 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 744) (ForAllInputs (DataStorePre (π.pc code 744) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 744) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 744) 2 (.base 1 .none)) (Reg.operands [.gpr 2, .gpr 1] [])) #v[2, 1]
    (.letOp (n := 56) (.out (π.pc code 745) (movR64M64Effect (π.pc code 745) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 745) (ForAllInputs (DataLoadPre (π.pc code 745) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 745) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 745) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 58) (.out (π.pc code 746) (subR64M64Effect (π.pc code 746) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[56, 15]
    (.letOp (n := 59) (.exec (π.pc code 746) (ForAllInputs (DataLoadPre (π.pc code 746) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 746) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 746) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[56, 15]
    (.letOp (n := 60) (.out (π.pc code 747) (addR64M64Effect (π.pc code 747) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[58, 15]
    (.letOp (n := 61) (.exec (π.pc code 747) (ForAllInputs (DataLoadPre (π.pc code 747) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 747) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 747) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[58, 15]
    (.letOp (n := 62) (.out (π.pc code 748) (addR64R64Effect (π.pc code 748) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 60]
    (.letOp (n := 63) (.exec (π.pc code 748) (fun s => s.RIP = (π.pc code 748)) (addR64R64Effect (π.pc code 748) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 60]
    (.terminate (.br ⟨.local 250, RegMap.args [(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 62), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b248 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 741) (movR64M64Effect (π.pc code 741) 1 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 741) (ForAllInputs (DataLoadPre (π.pc code 741) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 741) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 741) 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 742) (testR64R64Effect (π.pc code 742) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 742) (fun s => s.RIP = (π.pc code 742)) (testR64R64Effect (π.pc code 742) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 267, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 249, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b247 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 739) (cmpMImm8Effect (π.pc code 739) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x70) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 739) (ForAllInputs (DataLoadPre (π.pc code 739) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 739) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 739) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x70) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 280, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 248, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b246 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 734) (movR64R64Effect (π.pc code 734) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 734) (fun s => s.RIP = (π.pc code 734)) (movR64R64Effect (π.pc code 734) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 735) (movR64M64Effect (π.pc code 735) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 735) (ForAllInputs (DataLoadPre (π.pc code 735) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 735) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 735) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 736) (subR64M64Effect (π.pc code 736) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[57, 15]
    (.letOp (n := 60) (.exec (π.pc code 736) (ForAllInputs (DataLoadPre (π.pc code 736) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 736) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 736) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[57, 15]
    (.letOp (n := 61) (.out (π.pc code 737) (addR64M64Effect (π.pc code 737) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[59, 15]
    (.letOp (n := 62) (.out (π.pc code 737) (addR64M64Effect (π.pc code 737) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[59, 15]
    (.letOp (n := 63) (.exec (π.pc code 737) (ForAllInputs (DataLoadPre (π.pc code 737) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 737) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 737) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[59, 15]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 74, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 247, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b245 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 729) (xorR32R32Effect (π.pc code 729) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 729) (fun s => s.RIP = (π.pc code 729)) (xorR32R32Effect (π.pc code 729) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 730) (movR64Imm32Effect (π.pc code 730) 1 0xffffffff) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 730) (fun s => s.RIP = (π.pc code 730)) (movR64Imm32Effect (π.pc code 730) 1 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 731) (movR32Imm32Effect (π.pc code 731) 5 6 0x10) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 731) (fun s => s.RIP = (π.pc code 731)) (movR32Imm32Effect (π.pc code 731) 5 6 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 732) (movR64R64Effect (π.pc code 732) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 732) (fun s => s.RIP = (π.pc code 732)) (movR64R64Effect (π.pc code 732) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 63) (.out (π.pc code 733) (callEffect (fun _ => (π.sym "__intscan")) (π.pc code 734)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 733) (ForAllInputs (DataPushPre (π.pc code 733))) (callEffect (fun _ => (π.sym "__intscan")) (π.pc code 734)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 734⟩) #v[]
    (.terminate (.call ⟨.fn "__intscan", RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 246, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b244 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 726) (movR64M64Effect (π.pc code 726) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 726) (ForAllInputs (DataLoadPre (π.pc code 726) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 726) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 726) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 727) (ForAllInputs (DataStorePre (π.pc code 727) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 727) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 727) 1 (.base 0 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.terminate (.br ⟨.local 230, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b243 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 719) (movR64M64Effect (π.pc code 719) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 719) (ForAllInputs (DataLoadPre (π.pc code 719) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 719) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 719) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 720) (ForAllInputs (DataStorePre (π.pc code 720) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 720) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 720) 1 (.base 0 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 58) (.out (π.pc code 721) (movR64M64Effect (π.pc code 721) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 721) (ForAllInputs (DataLoadPre (π.pc code 721) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 721) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 721) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 60) (.out (π.pc code 722) (subR64M64Effect (π.pc code 722) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[58, 15]
    (.letOp (n := 61) (.exec (π.pc code 722) (ForAllInputs (DataLoadPre (π.pc code 722) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 722) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 722) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[58, 15]
    (.letOp (n := 62) (.out (π.pc code 723) (addR64M64Effect (π.pc code 723) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[60, 15]
    (.letOp (n := 63) (.exec (π.pc code 723) (ForAllInputs (DataLoadPre (π.pc code 723) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 723) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 723) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[60, 15]
    (.letOp (n := 64) (.out (π.pc code 724) (addR64R64Effect (π.pc code 724) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 62]
    (.letOp (n := 65) (.exec (π.pc code 724) (fun s => s.RIP = (π.pc code 724)) (addR64R64Effect (π.pc code 724) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 62]
    (.terminate (.br ⟨.local 250, RegMap.args [(0, 62), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b242 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 712) (movR64M64Effect (π.pc code 712) 7 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 712) (ForAllInputs (DataLoadPre (π.pc code 712) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 712) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 712) 7 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 713) (ForAllInputs (DataStorePre (π.pc code 713) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 713) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 713) 7 (.base 0 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 58) (.out (π.pc code 714) (movR64M64Effect (π.pc code 714) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 714) (ForAllInputs (DataLoadPre (π.pc code 714) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 714) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 714) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 60) (.out (π.pc code 715) (subR64M64Effect (π.pc code 715) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[58, 15]
    (.letOp (n := 61) (.exec (π.pc code 715) (ForAllInputs (DataLoadPre (π.pc code 715) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 715) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 715) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[58, 15]
    (.letOp (n := 62) (.out (π.pc code 716) (addR64M64Effect (π.pc code 716) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[60, 15]
    (.letOp (n := 63) (.exec (π.pc code 716) (ForAllInputs (DataLoadPre (π.pc code 716) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 716) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 716) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[60, 15]
    (.letOp (n := 64) (.out (π.pc code 717) (addR64R64Effect (π.pc code 717) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 62]
    (.letOp (n := 65) (.exec (π.pc code 717) (fun s => s.RIP = (π.pc code 717)) (addR64R64Effect (π.pc code 717) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 62]
    (.terminate (.br ⟨.local 250, RegMap.args [(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 64), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b241 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 709) (cmpMImm8Effect (π.pc code 709) 5 32 (.sib 4 none 0 (.d8 0x14)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 709) (ForAllInputs (DataLoadPre (π.pc code 709) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 709) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 709) 5 32 (.sib 4 none 0 (.d8 0x14)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 710) (movR64M64Effect (π.pc code 710) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 710) (ForAllInputs (DataLoadPre (π.pc code 710) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 710) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 710) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 243, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 242, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b240 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 706) (movR32M32LowEffect (π.pc code 706) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 706) (ForAllInputs (DataLoadPre (π.pc code 706) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 706) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 706) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 707) (testR32R32Effect (π.pc code 707) 2 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 707) (fun s => s.RIP = (π.pc code 707)) (testR32R32Effect (π.pc code 707) 2 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 269, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 241, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b239 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 704) (cmpMREffect (π.pc code 704) 5 64 0 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[0, 4]
    (.letOp (n := 56) (.exec (π.pc code 704) (ForAllInputs (DataLoadPre (π.pc code 704) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 704) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 704) 5 64 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 74, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 240, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b238 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 700) (ForAllInputs (DataStorePre (π.pc code 700) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 700) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 700) (.sib 4 none 0 (.d8 0x20)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 701) (xorR32R32Effect (π.pc code 701) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 701) (fun s => s.RIP = (π.pc code 701)) (xorR32R32Effect (π.pc code 701) 3 10 10) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 702) (ForAllInputs (DataStorePre (π.pc code 702) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 702) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 702) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 223, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 56), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b237 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 696) (leaR64Effect (π.pc code 696) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 696) (fun s => s.RIP = (π.pc code 696)) (leaR64Effect (π.pc code 696) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 697) (ForAllInputs (DataStorePre (π.pc code 697) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 697) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 697) 2 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 58) (.out (π.pc code 698) (movzxR32M8Effect (π.pc code 698) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 698) (ForAllInputs (DataLoadPre (π.pc code 698) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 698) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 698) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 235, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b236 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 693) (movR64M64Effect (π.pc code 693) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 693) (ForAllInputs (DataLoadPre (π.pc code 693) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 693) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 693) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 694) (cmpR64M64Effect (π.pc code 694) 0 (.base 15 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 694) (ForAllInputs (DataLoadPre (π.pc code 694) (fun s => AddrMode.addr (.base 15 (.d32 0xb8)) s ((π.pc code 694) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 694) 0 (.base 15 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 234, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 237, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b235 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 689) (addR32Imm8Effect (π.pc code 689) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 689) (fun s => s.RIP = (π.pc code 689)) (addR32Imm8Effect (π.pc code 689) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 690) (cdqeEffect (π.pc code 690) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 690) (fun s => s.RIP = (π.pc code 690)) (cdqeEffect (π.pc code 690) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 691) (cmpM8Imm8Effect (π.pc code 691) 5 (.sib 4 (some 0) 0 (.d8 0x50)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4, .gpr 0] []) (.flag .ZF)) #v[4, 57]
    (.letOp (n := 60) (.exec (π.pc code 691) (ForAllInputs (DataLoadPre (π.pc code 691) (fun s => AddrMode.addr (.sib 4 (some 0) 0 (.d8 0x50)) s ((π.pc code 691) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 691) 5 (.sib 4 (some 0) 0 (.d8 0x50)) 0x0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 238, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 236, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b234 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 687) (movR64R64Effect (π.pc code 687) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 687) (fun s => s.RIP = (π.pc code 687)) (movR64R64Effect (π.pc code 687) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 688) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 689)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 688) (ForAllInputs (DataPushPre (π.pc code 688))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 689)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 689⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 235, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b233 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 681) (movR64M64Effect (π.pc code 681) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 681) (ForAllInputs (DataLoadPre (π.pc code 681) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 681) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 681) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 682) (ForAllInputs (DataStorePre (π.pc code 682) (fun s => AddrMode.addr (.sib 0 (some 10) 0 .none) s ((π.pc code 682) + BitVec.ofNat 64 5)) 1)) (movM8Imm8RexEffect (π.pc code 682) (.sib 0 (some 10) 0 .none) 0x0) (Reg.operands [.gpr 0, .gpr 10] [])) #v[55, 10]
    (.letOp (n := 58) (.out (π.pc code 683) (movR64M64Effect (π.pc code 683) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 683) (ForAllInputs (DataLoadPre (π.pc code 683) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 683) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 683) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 60) (.out (π.pc code 684) (subR64M64Effect (π.pc code 684) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[58, 15]
    (.letOp (n := 61) (.exec (π.pc code 684) (ForAllInputs (DataLoadPre (π.pc code 684) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 684) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 684) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[58, 15]
    (.letOp (n := 62) (.out (π.pc code 685) (addR64M64Effect (π.pc code 685) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[60, 15]
    (.letOp (n := 63) (.exec (π.pc code 685) (ForAllInputs (DataLoadPre (π.pc code 685) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 685) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 685) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[60, 15]
    (.terminate (.br ⟨.local 269, RegMap.args [(0, 62), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b232 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 679) (cmpMImm8Effect (π.pc code 679) 6 64 (.sib 4 none 0 (.d8 0x18)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 679) (ForAllInputs (DataLoadPre (π.pc code 679) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 679) + BitVec.ofNat 64 6)) 8)) (cmpMImm8Effect (π.pc code 679) 6 64 (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 268, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 233, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b231 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 678) (ForAllInputs (DataStorePre (π.pc code 678) (fun s => AddrMode.addr (.sib 0 (some 10) 2 .none) s ((π.pc code 678) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 678) 8 (.sib 0 (some 10) 2 .none) 0x0) (Reg.operands [.gpr 0, .gpr 10] [])) #v[0, 10]
    (.terminate (.br ⟨.local 232, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b230 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 675) (movR64M64Effect (π.pc code 675) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 675) (ForAllInputs (DataLoadPre (π.pc code 675) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 675) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 675) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 676) (testR64R64Effect (π.pc code 676) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 676) (fun s => s.RIP = (π.pc code 676)) (testR64R64Effect (π.pc code 676) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 232, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 231, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b229 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 673) (movR64M64Effect (π.pc code 673) 7 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 673) (ForAllInputs (DataLoadPre (π.pc code 673) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 673) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 673) 7 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 674) (ForAllInputs (DataStorePre (π.pc code 674) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 674) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 674) 7 (.base 0 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[55, 0]
    (.terminate (.br ⟨.local 230, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b228 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 670) (cmpMImm8Effect (π.pc code 670) 5 32 (.sib 4 none 0 (.d8 0x14)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 670) (ForAllInputs (DataLoadPre (π.pc code 670) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 670) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 670) 5 32 (.sib 4 none 0 (.d8 0x14)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 671) (movR64M64Effect (π.pc code 671) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 671) (ForAllInputs (DataLoadPre (π.pc code 671) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 671) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 671) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 244, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 229, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b227 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 667) (movR32M32LowEffect (π.pc code 667) 6 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 667) (ForAllInputs (DataLoadPre (π.pc code 667) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 667) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 667) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 668) (testR32R32Effect (π.pc code 668) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 668) (fun s => s.RIP = (π.pc code 668)) (testR32R32Effect (π.pc code 668) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 230, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 228, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b226 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 665) (cmpMImm8Effect (π.pc code 665) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x63) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 665) (ForAllInputs (DataLoadPre (π.pc code 665) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 665) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 665) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x63) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 239, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 227, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b225 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 662) (subR64M64Effect (π.pc code 662) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[0, 15]
    (.letOp (n := 56) (.exec (π.pc code 662) (ForAllInputs (DataLoadPre (π.pc code 662) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 662) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 662) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[0, 15]
    (.letOp (n := 57) (.out (π.pc code 663) (addR64M64Effect (π.pc code 663) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[55, 15]
    (.letOp (n := 58) (.out (π.pc code 663) (addR64M64Effect (π.pc code 663) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[55, 15]
    (.letOp (n := 59) (.exec (π.pc code 663) (ForAllInputs (DataLoadPre (π.pc code 663) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 663) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 663) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 74, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 226, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b224 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 660) (subR64Imm8Effect (π.pc code 660) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 660) (fun s => s.RIP = (π.pc code 660)) (subR64Imm8Effect (π.pc code 660) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 661) (ForAllInputs (DataStorePre (π.pc code 661) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 661) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 661) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.terminate (.br ⟨.local 225, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b223 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 657) (cmpMImm8Effect (π.pc code 657) 8 64 (.base 15 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 15] []) (.flag .SF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 657) (ForAllInputs (DataLoadPre (π.pc code 657) (fun s => AddrMode.addr (.base 15 (.d32 0xc0)) s ((π.pc code 657) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 657) 8 64 (.base 15 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 658) (movR64M64Effect (π.pc code 658) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 658) (ForAllInputs (DataLoadPre (π.pc code 658) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 658) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 658) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 225, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 224, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b222 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 656) (ForAllInputs (DataStorePre (π.pc code 656) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 656) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 656) (.sib 4 none 0 (.d8 0x20)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 223, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b221 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 654) (movR64M64Effect (π.pc code 654) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 654) (ForAllInputs (DataLoadPre (π.pc code 654) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 654) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 654) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 655) (ForAllInputs (DataStorePre (π.pc code 655) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 655) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 655) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 222, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b220 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 650) (leaR64Effect (π.pc code 650) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 650) (fun s => s.RIP = (π.pc code 650)) (leaR64Effect (π.pc code 650) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 651) (ForAllInputs (DataStorePre (π.pc code 651) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 651) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 651) 2 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 58) (.out (π.pc code 652) (movzxR32M8Effect (π.pc code 652) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 652) (ForAllInputs (DataLoadPre (π.pc code 652) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 652) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 652) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 217, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b219 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 647) (movR64M64Effect (π.pc code 647) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 647) (ForAllInputs (DataLoadPre (π.pc code 647) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 647) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 647) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 648) (cmpR64M64Effect (π.pc code 648) 0 (.base 15 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 648) (ForAllInputs (DataLoadPre (π.pc code 648) (fun s => AddrMode.addr (.base 15 (.d32 0xb8)) s ((π.pc code 648) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 648) 0 (.base 15 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 215, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 220, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b218 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 644) (movR64M64Effect (π.pc code 644) 1 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 644) (ForAllInputs (DataLoadPre (π.pc code 644) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 644) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 644) 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 645) (addR64Imm8Effect (π.pc code 645) 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 645) (fun s => s.RIP = (π.pc code 645)) (addR64Imm8Effect (π.pc code 645) 10 0x1) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.exec (π.pc code 646) (ForAllInputs (DataStorePre (π.pc code 646) (fun s => AddrMode.addr (.sib 1 (some 10) 0 (.d8 0xff)) s ((π.pc code 646) + BitVec.ofNat 64 5)) 1)) (movM8R8Effect (π.pc code 646) 5 0 (.sib 1 (some 10) 0 (.d8 0xff))) (Reg.operands [.gpr 0, .gpr 1, .gpr 10] [])) #v[0, 55, 57]
    (.terminate (.br ⟨.local 219, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b217 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 640) (leaR32Effect (π.pc code 640) 3 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 640) (fun s => s.RIP = (π.pc code 640)) (leaR32Effect (π.pc code 640) 3 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 641) (movsxdR64R32Effect (π.pc code 641) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 641) (fun s => s.RIP = (π.pc code 641)) (movsxdR64R32Effect (π.pc code 641) 3 2 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 642) (cmpM8Imm8Effect (π.pc code 642) 5 (.sib 4 (some 2) 0 (.d8 0x50)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4, .gpr 2] []) (.flag .ZF)) #v[4, 57]
    (.letOp (n := 60) (.exec (π.pc code 642) (ForAllInputs (DataLoadPre (π.pc code 642) (fun s => AddrMode.addr (.sib 4 (some 2) 0 (.d8 0x50)) s ((π.pc code 642) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 642) 5 (.sib 4 (some 2) 0 (.d8 0x50)) 0x0) (Reg.operands [.gpr 4, .gpr 2] [])) #v[4, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 221, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 218, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b216 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 639) (movR64M64Effect (π.pc code 639) 10 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 639) (ForAllInputs (DataLoadPre (π.pc code 639) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 639) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 639) 10 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 217, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b215 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 636) (movR64R64Effect (π.pc code 636) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 636) (fun s => s.RIP = (π.pc code 636)) (movR64R64Effect (π.pc code 636) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 637) (ForAllInputs (DataStorePre (π.pc code 637) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 637) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 637) 10 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 58) (.out (π.pc code 638) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 639)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 638) (ForAllInputs (DataPushPre (π.pc code 638))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 639)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 639⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 216, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b214 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 634) (movR64M64Effect (π.pc code 634) 10 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 634) (ForAllInputs (DataLoadPre (π.pc code 634) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 634) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 634) 10 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 208, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b213 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 631) (movR64R64Effect (π.pc code 631) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 631) (fun s => s.RIP = (π.pc code 631)) (movR64R64Effect (π.pc code 631) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 632) (ForAllInputs (DataStorePre (π.pc code 632) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 632) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 632) 10 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 58) (.out (π.pc code 633) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 634)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 633) (ForAllInputs (DataPushPre (π.pc code 633))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 634)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 634⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 214, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b212 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 628) (ForAllInputs (DataStorePre (π.pc code 628) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 628) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 628) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 629) (movR64M64Effect (π.pc code 629) 2 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 629) (ForAllInputs (DataLoadPre (π.pc code 629) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 629) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 629) 2 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 205, RegMap.args [(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b211 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 625) (ForAllInputs (DataStorePre (π.pc code 625) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 625) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 625) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 626) (testR64R64Effect (π.pc code 626) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 57) (.exec (π.pc code 626) (fun s => s.RIP = (π.pc code 626)) (testR64R64Effect (π.pc code 626) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 283, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 212, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b210 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 618) (movR64M64Effect (π.pc code 618) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 618) (ForAllInputs (DataLoadPre (π.pc code 618) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 618) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 618) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 619) (movR64R64Effect (π.pc code 619) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 619) (fun s => s.RIP = (π.pc code 619)) (movR64R64Effect (π.pc code 619) 7 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.exec (π.pc code 620) (ForAllInputs (DataStorePre (π.pc code 620) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 620) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 620) 2 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 60) (.out (π.pc code 621) (leaR64Effect (π.pc code 621) 0 (.sib 0 (some 0) 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[55, 55]
    (.letOp (n := 61) (.exec (π.pc code 621) (fun s => s.RIP = (π.pc code 621)) (leaR64Effect (π.pc code 621) 0 (.sib 0 (some 0) 0 (.d8 0x1))) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 62) (.out (π.pc code 622) (movR64R64Effect (π.pc code 622) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 622) (fun s => s.RIP = (π.pc code 622)) (movR64R64Effect (π.pc code 622) 6 0) (Reg.operands [.gpr 0] [])) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 623) (ForAllInputs (DataStorePre (π.pc code 623) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 623) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 623) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[60, 4]
    (.letOp (n := 65) (.out (π.pc code 624) (callEffect (fun _ => (π.sym "realloc")) (π.pc code 625)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 624) (ForAllInputs (DataPushPre (π.pc code 624))) (callEffect (fun _ => (π.sym "realloc")) (π.pc code 625)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 625⟩) #v[]
    (.terminate (.call ⟨.fn "realloc", RegMap.args [(0, 60), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 62), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 211, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b209 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 613) (movR64M64Effect (π.pc code 613) 1 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 613) (ForAllInputs (DataLoadPre (π.pc code 613) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 613) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 613) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 614) (leaR64Effect (π.pc code 614) 2 (.base 10 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 614) (fun s => s.RIP = (π.pc code 614)) (leaR64Effect (π.pc code 614) 2 (.base 10 (.d8 0x1))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.exec (π.pc code 615) (ForAllInputs (DataStorePre (π.pc code 615) (fun s => AddrMode.addr (.sib 1 (some 10) 0 .none) s ((π.pc code 615) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 615) 4 0 (.sib 1 (some 10) 0 .none)) (Reg.operands [.gpr 0, .gpr 1, .gpr 10] [])) #v[0, 55, 10]
    (.letOp (n := 60) (.out (π.pc code 616) (cmpMREffect (π.pc code 616) 5 64 2 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 4] []) (.flag .ZF)) #v[57, 4]
    (.letOp (n := 61) (.exec (π.pc code 616) (ForAllInputs (DataLoadPre (π.pc code 616) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 616) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 616) 5 64 2 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 62) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 205, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 210, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b208 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 609) (leaR32Effect (π.pc code 609) 3 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 609) (fun s => s.RIP = (π.pc code 609)) (leaR32Effect (π.pc code 609) 3 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 610) (movsxdR64R32Effect (π.pc code 610) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 610) (fun s => s.RIP = (π.pc code 610)) (movsxdR64R32Effect (π.pc code 610) 3 2 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 611) (cmpM8Imm8Effect (π.pc code 611) 5 (.sib 4 (some 2) 0 (.d8 0x50)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4, .gpr 2] []) (.flag .ZF)) #v[4, 57]
    (.letOp (n := 60) (.exec (π.pc code 611) (ForAllInputs (DataLoadPre (π.pc code 611) (fun s => AddrMode.addr (.sib 4 (some 2) 0 (.d8 0x50)) s ((π.pc code 611) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 611) 5 (.sib 4 (some 2) 0 (.d8 0x50)) 0x0) (Reg.operands [.gpr 4, .gpr 2] [])) #v[4, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 222, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 209, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b207 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 606) (leaR64Effect (π.pc code 606) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 606) (fun s => s.RIP = (π.pc code 606)) (leaR64Effect (π.pc code 606) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 607) (ForAllInputs (DataStorePre (π.pc code 607) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 607) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 607) 2 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 58) (.out (π.pc code 608) (movzxR32M8Effect (π.pc code 608) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 608) (ForAllInputs (DataLoadPre (π.pc code 608) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 608) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 608) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 208, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b206 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 603) (movR64M64Effect (π.pc code 603) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 603) (ForAllInputs (DataLoadPre (π.pc code 603) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 603) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 603) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 604) (cmpR64M64Effect (π.pc code 604) 0 (.base 15 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 604) (ForAllInputs (DataLoadPre (π.pc code 604) (fun s => AddrMode.addr (.base 15 (.d32 0xb8)) s ((π.pc code 604) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 604) 0 (.base 15 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 213, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 207, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b205 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 602) (movR64R64Effect (π.pc code 602) 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2] []) (.reg (.gpr 10))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 602) (fun s => s.RIP = (π.pc code 602)) (movR64R64Effect (π.pc code 602) 10 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 206, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b204 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 600) (xorR32R32Effect (π.pc code 600) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 600) (fun s => s.RIP = (π.pc code 600)) (xorR32R32Effect (π.pc code 600) 3 10 10) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 206, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b203 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 597) (ForAllInputs (DataStorePre (π.pc code 597) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 597) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 597) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 598) (testR64R64Effect (π.pc code 598) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 57) (.exec (π.pc code 598) (fun s => s.RIP = (π.pc code 598)) (testR64R64Effect (π.pc code 598) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 194, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 204, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b202 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 595) (movR64M64Effect (π.pc code 595) 7 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 595) (ForAllInputs (DataLoadPre (π.pc code 595) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 595) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 595) 7 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 596) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 597)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 596) (ForAllInputs (DataPushPre (π.pc code 596))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 597)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 597⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 203, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b201 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 591) (xorR32R32Effect (π.pc code 591) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 591) (fun s => s.RIP = (π.pc code 591)) (xorR32R32Effect (π.pc code 591) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 592) (movR64M64Effect (π.pc code 592) 10 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 592) (ForAllInputs (DataLoadPre (π.pc code 592) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 592) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 592) 10 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 593) (ForAllInputs (DataStorePre (π.pc code 593) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 593) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 593) 9 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 223, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b200 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 589) (testR32R32Effect (π.pc code 589) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 589) (fun s => s.RIP = (π.pc code 589)) (testR32R32Effect (π.pc code 589) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 272, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 201, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b199 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 586) (movR64R64Effect (π.pc code 586) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 586) (fun s => s.RIP = (π.pc code 586)) (movR64R64Effect (π.pc code 586) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 587) (ForAllInputs (DataStorePre (π.pc code 587) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 587) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 587) 10 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 58) (.out (π.pc code 588) (callEffect (fun _ => (π.sym "mbsinit")) (π.pc code 589)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 588) (ForAllInputs (DataPushPre (π.pc code 588))) (callEffect (fun _ => (π.sym "mbsinit")) (π.pc code 589)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 589⟩) #v[]
    (.terminate (.call ⟨.fn "mbsinit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 200, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b198 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 583) (movR64M64Effect (π.pc code 583) 10 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 583) (ForAllInputs (DataLoadPre (π.pc code 583) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 583) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 583) 10 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 584) (movR32R32Effect (π.pc code 584) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 584) (fun s => s.RIP = (π.pc code 584)) (movR32R32Effect (π.pc code 584) 2 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 181, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b197 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 580) (movR64R64Effect (π.pc code 580) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 580) (fun s => s.RIP = (π.pc code 580)) (movR64R64Effect (π.pc code 580) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 581) (ForAllInputs (DataStorePre (π.pc code 581) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 581) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 581) 10 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 58) (.out (π.pc code 582) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 583)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 582) (ForAllInputs (DataPushPre (π.pc code 582))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 583)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 583⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 198, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b196 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 577) (xorR32R32Effect (π.pc code 577) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 577) (fun s => s.RIP = (π.pc code 577)) (xorR32R32Effect (π.pc code 577) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 578) (ForAllInputs (DataStorePre (π.pc code 578) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 578) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 578) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b195 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 575) (testR32R32Effect (π.pc code 575) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 575) (fun s => s.RIP = (π.pc code 575)) (testR32R32Effect (π.pc code 575) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 273, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 196, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b194 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 573) (xorR32R32Effect (π.pc code 573) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 573) (fun s => s.RIP = (π.pc code 573)) (xorR32R32Effect (π.pc code 573) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 574) (ForAllInputs (DataStorePre (π.pc code 574) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 574) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 574) 3 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 195, RegMap.args [(0, 0), (1, 1), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b193 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 570) (ForAllInputs (DataStorePre (π.pc code 570) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 570) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 570) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 571) (testR64R64Effect (π.pc code 571) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 57) (.exec (π.pc code 571) (fun s => s.RIP = (π.pc code 571)) (testR64R64Effect (π.pc code 571) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 58) (.pure (condOp 5)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 178, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 194, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b192 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 567) (movR64M64Effect (π.pc code 567) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 567) (ForAllInputs (DataLoadPre (π.pc code 567) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 567) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 567) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 568) (leaR64Effect (π.pc code 568) 7 (.abs (some 0) 2 0x0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 568) (fun s => s.RIP = (π.pc code 568)) (leaR64Effect (π.pc code 568) 7 (.abs (some 0) 2 0x0)) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 569) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 570)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 569) (ForAllInputs (DataPushPre (π.pc code 569))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 570)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 570⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 193, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b191 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 564) (ForAllInputs (DataStorePre (π.pc code 564) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 564) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 564) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 565) (movR64M64Effect (π.pc code 565) 10 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 565) (ForAllInputs (DataLoadPre (π.pc code 565) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 565) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 565) 10 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 179, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 56), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b190 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 562) (testR64R64Effect (π.pc code 562) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 562) (fun s => s.RIP = (π.pc code 562)) (testR64R64Effect (π.pc code 562) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 195, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 191, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b189 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 556) (leaR64Effect (π.pc code 556) 0 (.sib 0 (some 0) 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 556) (fun s => s.RIP = (π.pc code 556)) (leaR64Effect (π.pc code 556) 0 (.sib 0 (some 0) 0 (.d8 0x1))) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 557) (movR64M64Effect (π.pc code 557) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 557) (ForAllInputs (DataLoadPre (π.pc code 557) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 557) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 557) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 558) (ForAllInputs (DataStorePre (π.pc code 558) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 558) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 558) 10 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 60) (.out (π.pc code 559) (leaR64Effect (π.pc code 559) 6 (.abs (some 0) 2 0x0)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 559) (fun s => s.RIP = (π.pc code 559)) (leaR64Effect (π.pc code 559) 6 (.abs (some 0) 2 0x0)) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 560) (ForAllInputs (DataStorePre (π.pc code 560) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 560) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 560) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 63) (.out (π.pc code 561) (callEffect (fun _ => (π.sym "realloc")) (π.pc code 562)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 561) (ForAllInputs (DataPushPre (π.pc code 561))) (callEffect (fun _ => (π.sym "realloc")) (π.pc code 562)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 562⟩) #v[]
    (.terminate (.call ⟨.fn "realloc", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 60), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 190, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b188 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 553) (movR32M32Effect (π.pc code 553) 11 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 4] []) (.reg (.gpr 11))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 553) (ForAllInputs (DataLoadPre (π.pc code 553) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 553) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 553) 11 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 554) (testR32R32Effect (π.pc code 554) 3 11 11) (EffectPart.reads (.flag .ZF) [.gpr 11, .gpr 11] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 554) (fun s => s.RIP = (π.pc code 554)) (testR32R32Effect (π.pc code 554) 3 11 11) (Reg.operands [.gpr 11, .gpr 11] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 179, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 189, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b187 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 550) (movR64M64Effect (π.pc code 550) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 550) (ForAllInputs (DataLoadPre (π.pc code 550) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 550) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 550) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 551) (cmpR64R64Effect (π.pc code 551) 10 0) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 0] []) (.flag .ZF)) #v[10, 55]
    (.letOp (n := 58) (.exec (π.pc code 551) (fun s => s.RIP = (π.pc code 551)) (cmpR64R64Effect (π.pc code 551) 10 0) (Reg.operands [.gpr 10, .gpr 0] [])) #v[10, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 179, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 188, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b186 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 547) (movR32M32LowEffect (π.pc code 547) 0 (.sib 4 none 0 (.d8 0x44))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 547) (ForAllInputs (DataLoadPre (π.pc code 547) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x44)) s ((π.pc code 547) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 547) 0 (.sib 4 none 0 (.d8 0x44))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 548) (ForAllInputs (DataStorePre (π.pc code 548) (fun s => AddrMode.addr (.sib 1 (some 10) 2 .none) s ((π.pc code 548) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 548) 0 (.sib 1 (some 10) 2 .none)) (Reg.operands [.gpr 0, .gpr 1, .gpr 10] [])) #v[55, 1, 10]
    (.letOp (n := 58) (.out (π.pc code 549) (addR64Imm8Effect (π.pc code 549) 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 59) (.exec (π.pc code 549) (fun s => s.RIP = (π.pc code 549)) (addR64Imm8Effect (π.pc code 549) 10 0x1) (Reg.operands [.gpr 10] [])) #v[10]
    (.terminate (.br ⟨.local 187, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 58), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b185 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 544) (movR64M64Effect (π.pc code 544) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 544) (ForAllInputs (DataLoadPre (π.pc code 544) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 544) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 544) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 545) (testR64R64Effect (π.pc code 545) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 545) (fun s => s.RIP = (π.pc code 545)) (testR64R64Effect (π.pc code 545) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 187, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 186, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b184 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 542) (cmpR64Imm8Effect (π.pc code 542) 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 542) (fun s => s.RIP = (π.pc code 542)) (cmpR64Imm8Effect (π.pc code 542) 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 272, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 185, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b183 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 539) (movR64M64Effect (π.pc code 539) 10 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 539) (ForAllInputs (DataLoadPre (π.pc code 539) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 539) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 539) 10 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 540) (cmpR64Imm8Effect (π.pc code 540) 0 0xfe) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 540) (fun s => s.RIP = (π.pc code 540)) (cmpR64Imm8Effect (π.pc code 540) 0 0xfe) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 179, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 184, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b182 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 532) (movR64M64Effect (π.pc code 532) 6 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 532) (ForAllInputs (DataLoadPre (π.pc code 532) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 532) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 532) 6 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 533) (ForAllInputs (DataStorePre (π.pc code 533) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x43)) s ((π.pc code 533) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 533) 4 2 (.sib 4 none 0 (.d8 0x43))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 58) (.out (π.pc code 534) (leaR64Effect (π.pc code 534) 7 (.sib 4 none 0 (.d8 0x44))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 534) (fun s => s.RIP = (π.pc code 534)) (leaR64Effect (π.pc code 534) 7 (.sib 4 none 0 (.d8 0x44))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 535) (movR64R64Effect (π.pc code 535) 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 61) (.exec (π.pc code 535) (fun s => s.RIP = (π.pc code 535)) (movR64R64Effect (π.pc code 535) 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 62) (.out (π.pc code 536) (movR32Imm32Effect (π.pc code 536) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 63) (.exec (π.pc code 536) (fun s => s.RIP = (π.pc code 536)) (movR32Imm32Effect (π.pc code 536) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.exec (π.pc code 537) (ForAllInputs (DataStorePre (π.pc code 537) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 537) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 537) 10 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 65) (.out (π.pc code 538) (callEffect (fun _ => (π.sym "mbrtowc")) (π.pc code 539)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 538) (ForAllInputs (DataPushPre (π.pc code 538))) (callEffect (fun _ => (π.sym "mbrtowc")) (π.pc code 539)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 539⟩) #v[]
    (.terminate (.call ⟨.fn "mbrtowc", RegMap.args [(0, 0), (1, 60), (2, 62), (3, 3), (4, 65), (5, 5), (6, 55), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 183, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b181 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 528) (leaR32Effect (π.pc code 528) 3 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 528) (fun s => s.RIP = (π.pc code 528)) (leaR32Effect (π.pc code 528) 3 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 529) (cdqeEffect (π.pc code 529) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 529) (fun s => s.RIP = (π.pc code 529)) (cdqeEffect (π.pc code 529) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 530) (cmpM8Imm8Effect (π.pc code 530) 5 (.sib 4 (some 0) 0 (.d8 0x50)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4, .gpr 0] []) (.flag .ZF)) #v[4, 57]
    (.letOp (n := 60) (.exec (π.pc code 530) (ForAllInputs (DataLoadPre (π.pc code 530) (fun s => AddrMode.addr (.sib 4 (some 0) 0 (.d8 0x50)) s ((π.pc code 530) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 530) 5 (.sib 4 (some 0) 0 (.d8 0x50)) 0x0) (Reg.operands [.gpr 4, .gpr 0] [])) #v[4, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 199, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 182, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b180 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 525) (leaR64Effect (π.pc code 525) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 525) (fun s => s.RIP = (π.pc code 525)) (leaR64Effect (π.pc code 525) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 526) (ForAllInputs (DataStorePre (π.pc code 526) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 526) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 526) 2 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 58) (.out (π.pc code 527) (movzxR32M8Effect (π.pc code 527) 3 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 527) (ForAllInputs (DataLoadPre (π.pc code 527) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 527) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 527) 3 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 181, RegMap.args [(0, 0), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b179 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 522) (movR64M64Effect (π.pc code 522) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 522) (ForAllInputs (DataLoadPre (π.pc code 522) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 522) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 522) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 523) (cmpR64M64Effect (π.pc code 523) 0 (.base 15 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 523) (ForAllInputs (DataLoadPre (π.pc code 523) (fun s => AddrMode.addr (.base 15 (.d32 0xb8)) s ((π.pc code 523) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 523) 0 (.base 15 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 197, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 180, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b178 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 517) (leaR64Effect (π.pc code 517) 0 (.sib 4 none 0 (.d8 0x43))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 517) (fun s => s.RIP = (π.pc code 517)) (leaR64Effect (π.pc code 517) 0 (.sib 4 none 0 (.d8 0x43))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 518) (xorR32R32Effect (π.pc code 518) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 518) (fun s => s.RIP = (π.pc code 518)) (xorR32R32Effect (π.pc code 518) 3 10 10) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 519) (leaR64Effect (π.pc code 519) 12 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 519) (fun s => s.RIP = (π.pc code 519)) (leaR64Effect (π.pc code 519) 12 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 520) (ForAllInputs (DataStorePre (π.pc code 520) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 520) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 520) (.sib 4 none 0 (.d8 0x48)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 521) (ForAllInputs (DataStorePre (π.pc code 521) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 521) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 521) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 179, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 57), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b177 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 512) (movR64M64Effect (π.pc code 512) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 512) (ForAllInputs (DataLoadPre (π.pc code 512) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 512) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 512) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 513) (movR32M32Effect (π.pc code 513) 12 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 513) (ForAllInputs (DataLoadPre (π.pc code 513) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 513) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 513) 12 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 514) (ForAllInputs (DataStorePre (π.pc code 514) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 514) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 514) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 60) (.out (π.pc code 515) (testR32R32Effect (π.pc code 515) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 61) (.exec (π.pc code 515) (fun s => s.RIP = (π.pc code 515)) (testR32R32Effect (π.pc code 515) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[57, 57]
    (.letOp (n := 62) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 192, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 178, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b176 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 510) (ForAllInputs (DataStorePre (π.pc code 510) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 510) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 510) (.sib 4 none 0 (.d8 0x30)) 0x1f) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 149, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b175 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 507) (movzxR32R8Effect (π.pc code 507) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 507) (fun s => s.RIP = (π.pc code 507)) (movzxR32R8Effect (π.pc code 507) 3 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 508) (movR32R32Effect (π.pc code 508) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 508) (fun s => s.RIP = (π.pc code 508)) (movR32R32Effect (π.pc code 508) 2 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 171, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b174 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 504) (movzxR32M8Effect (π.pc code 504) 5 1 (.base 14 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 504) (ForAllInputs (DataLoadPre (π.pc code 504) (fun s => AddrMode.addr (.base 14 (.d8 0x1)) s ((π.pc code 504) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 504) 5 1 (.base 14 (.d8 0x1))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 505) (cmpR8Imm8Effect (π.pc code 505) 3 2 0x2d) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 505) (fun s => s.RIP = (π.pc code 505)) (cmpR8Imm8Effect (π.pc code 505) 3 2 0x2d) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 163, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 175, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b173 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 502) (testR8R8Effect (π.pc code 502) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 502) (fun s => s.RIP = (π.pc code 502)) (testR8R8Effect (π.pc code 502) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 72, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 174, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b172 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 500) (cmpR8Imm8Effect (π.pc code 500) 3 2 0x5d) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 500) (fun s => s.RIP = (π.pc code 500)) (cmpR8Imm8Effect (π.pc code 500) 3 2 0x5d) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 176, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 173, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b171 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 496) (addR32Imm8Effect (π.pc code 496) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 496) (fun s => s.RIP = (π.pc code 496)) (addR32Imm8Effect (π.pc code 496) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 497) (addR64Imm8Effect (π.pc code 497) 14 0x1) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 497) (fun s => s.RIP = (π.pc code 497)) (addR64Imm8Effect (π.pc code 497) 14 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 498) (cdqeEffect (π.pc code 498) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 498) (fun s => s.RIP = (π.pc code 498)) (cdqeEffect (π.pc code 498) 2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 499) (ForAllInputs (DataStorePre (π.pc code 499) (fun s => AddrMode.addr (.sib 4 (some 0) 0 (.d8 0x50)) s ((π.pc code 499) + BitVec.ofNat 64 5)) 1)) (movM8R8Effect (π.pc code 499) 5 6 (.sib 4 (some 0) 0 (.d8 0x50))) (Reg.operands [.gpr 6, .gpr 4, .gpr 0] [])) #v[6, 4, 59]
    (.terminate (.br ⟨.local 172, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b170 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 494) (movzxR32M8Effect (π.pc code 494) 5 2 (.base 14 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 494) (ForAllInputs (DataLoadPre (π.pc code 494) (fun s => AddrMode.addr (.base 14 (.d8 0x2)) s ((π.pc code 494) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 494) 5 2 (.base 14 (.d8 0x2))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 495) (addR64Imm8Effect (π.pc code 495) 14 0x1) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 495) (fun s => s.RIP = (π.pc code 495)) (addR64Imm8Effect (π.pc code 495) 14 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 171, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b169 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 491) (ForAllInputs (DataStorePre (π.pc code 491) (fun s => AddrMode.addr (.sib 1 (some 2) 0 .none) s ((π.pc code 491) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 491) 4 6 (.sib 1 (some 2) 0 .none)) (Reg.operands [.gpr 6, .gpr 1, .gpr 2] [])) #v[6, 1, 2]
    (.letOp (n := 56) (.out (π.pc code 492) (addR64Imm8Effect (π.pc code 492) 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 492) (fun s => s.RIP = (π.pc code 492)) (addR64Imm8Effect (π.pc code 492) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 168, RegMap.args [(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b168 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 489) (cmpR32R32Effect (π.pc code 489) 2 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[0, 2]
    (.letOp (n := 56) (.out (π.pc code 489) (cmpR32R32Effect (π.pc code 489) 2 0 2) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 2] []) (.flag .SF)) #v[0, 2]
    (.letOp (n := 57) (.out (π.pc code 489) (cmpR32R32Effect (π.pc code 489) 2 0 2) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 2] []) (.flag .OF)) #v[0, 2]
    (.letOp (n := 58) (.exec (π.pc code 489) (fun s => s.RIP = (π.pc code 489)) (cmpR32R32Effect (π.pc code 489) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 170, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 169, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b167 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 485) (movzxR32M8Effect (π.pc code 485) 5 2 (.base 14 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 485) (ForAllInputs (DataLoadPre (π.pc code 485) (fun s => AddrMode.addr (.base 14 (.d8 0xff)) s ((π.pc code 485) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 485) 5 2 (.base 14 (.d8 0xff))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 486) (movzxR32R8Effect (π.pc code 486) 3 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 486) (fun s => s.RIP = (π.pc code 486)) (movzxR32R8Effect (π.pc code 486) 3 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 487) (leaR64Effect (π.pc code 487) 1 (.sib 4 none 0 (.d8 0x51))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 487) (fun s => s.RIP = (π.pc code 487)) (leaR64Effect (π.pc code 487) 1 (.sib 4 none 0 (.d8 0x51))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 488) (fun s => s.RIP = (π.pc code 488)) (fun _ => nopEffect (π.pc code 488) 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 168, RegMap.args [(0, 57), (1, 59), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b166 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 482) (ForAllInputs (DataStorePre (π.pc code 482) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 482) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 482) (.sib 4 none 0 (.d8 0x30)) 0x1f) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 483) (addR64Imm8Effect (π.pc code 483) 14 0x1) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 57) (.exec (π.pc code 483) (fun s => s.RIP = (π.pc code 483)) (addR64Imm8Effect (π.pc code 483) 14 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 149, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b165 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 479) (ForAllInputs (DataStorePre (π.pc code 479) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x7e)) s ((π.pc code 479) + BitVec.ofNat 64 5)) 1)) (movM8R8Effect (π.pc code 479) 5 6 (.sib 4 none 0 (.d8 0x7e))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 56) (.out (π.pc code 480) (cmpR8Imm8Effect (π.pc code 480) 3 1 0x5d) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 480) (fun s => s.RIP = (π.pc code 480)) (cmpR8Imm8Effect (π.pc code 480) 3 1 0x5d) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 58) (.pure (condOp 5)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 72, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 166, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b164 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 477) (cmpR8Imm8Effect (π.pc code 477) 3 1 0x5d) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 477) (fun s => s.RIP = (π.pc code 477)) (cmpR8Imm8Effect (π.pc code 477) 3 1 0x5d) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 167, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 165, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b163 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 475) (testR8R8Effect (π.pc code 475) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 475) (fun s => s.RIP = (π.pc code 475)) (testR8R8Effect (π.pc code 475) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 165, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 164, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b162 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 469) (movR32R32Effect (π.pc code 469) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 469) (fun s => s.RIP = (π.pc code 469)) (movR32R32Effect (π.pc code 469) 2 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 470) (movzxR32M8Effect (π.pc code 470) 5 2 (.base 14 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 470) (ForAllInputs (DataLoadPre (π.pc code 470) (fun s => AddrMode.addr (.base 14 (.d8 0x1)) s ((π.pc code 470) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 470) 5 2 (.base 14 (.d8 0x1))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 471) (addR64Imm8Effect (π.pc code 471) 14 0x1) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 471) (fun s => s.RIP = (π.pc code 471)) (addR64Imm8Effect (π.pc code 471) 14 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 472) (xorR32Imm8Effect (π.pc code 472) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 472) (fun s => s.RIP = (π.pc code 472)) (xorR32Imm8Effect (π.pc code 472) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 473) (ForAllInputs (DataStorePre (π.pc code 473) (fun s => AddrMode.addr (.sib 4 none 0 (.d32 0xae)) s ((π.pc code 473) + BitVec.ofNat 64 7)) 1)) (movM8R8Effect (π.pc code 473) 7 0 (.sib 4 none 0 (.d32 0xae))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.terminate (.br ⟨.local 159, RegMap.args [(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b161 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 463) (movR32R32Effect (π.pc code 463) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 463) (fun s => s.RIP = (π.pc code 463)) (movR32R32Effect (π.pc code 463) 2 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 464) (movzxR32M8Effect (π.pc code 464) 5 2 (.base 14 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 464) (ForAllInputs (DataLoadPre (π.pc code 464) (fun s => AddrMode.addr (.base 14 (.d8 0x1)) s ((π.pc code 464) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 464) 5 2 (.base 14 (.d8 0x1))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 465) (addR64Imm8Effect (π.pc code 465) 14 0x1) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 465) (fun s => s.RIP = (π.pc code 465)) (addR64Imm8Effect (π.pc code 465) 14 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 466) (xorR32Imm8Effect (π.pc code 466) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 466) (fun s => s.RIP = (π.pc code 466)) (xorR32Imm8Effect (π.pc code 466) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 467) (ForAllInputs (DataStorePre (π.pc code 467) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x7e)) s ((π.pc code 467) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 467) 4 0 (.sib 4 none 0 (.d8 0x7e))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.terminate (.br ⟨.local 159, RegMap.args [(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b160 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 460) (addR64Imm8Effect (π.pc code 460) 14 0x2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 460) (fun s => s.RIP = (π.pc code 460)) (addR64Imm8Effect (π.pc code 460) 14 0x2) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 461) (movR32Imm32Effect (π.pc code 461) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 461) (fun s => s.RIP = (π.pc code 461)) (movR32Imm32Effect (π.pc code 461) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 156, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b159 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 458) (xorR32Imm8Effect (π.pc code 458) 3 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 458) (fun s => s.RIP = (π.pc code 458)) (xorR32Imm8Effect (π.pc code 458) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 172, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b158 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 456) (cmpR8Imm8Effect (π.pc code 456) 3 2 0x5d) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 456) (fun s => s.RIP = (π.pc code 456)) (cmpR8Imm8Effect (π.pc code 456) 3 2 0x5d) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 162, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 159, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b157 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 451) (movzxR32M8Effect (π.pc code 451) 4 2 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 451) (ForAllInputs (DataLoadPre (π.pc code 451) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 451) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 451) 4 2 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.exec (π.pc code 452) (ForAllInputs (DataStorePre (π.pc code 452) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 452) + BitVec.ofNat 64 5)) 1)) (movM8Imm8Effect (π.pc code 452) (.sib 4 none 0 (.d8 0x50)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 453) (movR32M32LowEffect (π.pc code 453) 6 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 453) (ForAllInputs (DataLoadPre (π.pc code 453) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 453) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 453) 6 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 454) (cmpR8Imm8Effect (π.pc code 454) 3 2 0x2d) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 454) (fun s => s.RIP = (π.pc code 454)) (cmpR8Imm8Effect (π.pc code 454) 3 2 0x2d) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 161, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 158, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 58), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b156 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 447) (movR32Imm32Effect (π.pc code 447) 5 2 0x101) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 447) (fun s => s.RIP = (π.pc code 447)) (movR32Imm32Effect (π.pc code 447) 5 2 0x101) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 448) (leaR64Effect (π.pc code 448) 7 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 448) (fun s => s.RIP = (π.pc code 448)) (leaR64Effect (π.pc code 448) 7 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 449) (ForAllInputs (DataStorePre (π.pc code 449) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 449) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 449) 6 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 60) (.out (π.pc code 450) (callEffect (fun _ => (π.sym "memset")) (π.pc code 451)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 450) (ForAllInputs (DataPushPre (π.pc code 450))) (callEffect (fun _ => (π.sym "memset")) (π.pc code 451)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 451⟩) #v[]
    (.terminate (.call ⟨.fn "memset", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 60), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 157, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b155 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 445) (addR64Imm8Effect (π.pc code 445) 14 0x1) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 445) (fun s => s.RIP = (π.pc code 445)) (addR64Imm8Effect (π.pc code 445) 14 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 446) (xorR32R32Effect (π.pc code 446) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 446) (fun s => s.RIP = (π.pc code 446)) (xorR32R32Effect (π.pc code 446) 2 6 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 156, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b154 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 443) (cmpM8Imm8Effect (π.pc code 443) 5 (.base 14 (.d8 0x1)) 0x5e) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 443) (ForAllInputs (DataLoadPre (π.pc code 443) (fun s => AddrMode.addr (.base 14 (.d8 0x1)) s ((π.pc code 443) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 443) 5 (.base 14 (.d8 0x1)) 0x5e) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 160, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 155, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b153 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 438) (ForAllInputs (DataStorePre (π.pc code 438) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5a)) s ((π.pc code 438) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 438) 8 (.sib 4 none 0 (.d8 0x5a)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 439) (ForAllInputs (DataStorePre (π.pc code 439) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x5e)) s ((π.pc code 439) + BitVec.ofNat 64 5)) 1)) (movM8Imm8Effect (π.pc code 439) (.sib 4 none 0 (.d8 0x5e)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 440) (ForAllInputs (DataStorePre (π.pc code 440) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x71)) s ((π.pc code 440) + BitVec.ofNat 64 5)) 1)) (movM8Imm8Effect (π.pc code 440) (.sib 4 none 0 (.d8 0x71)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 441) (ForAllInputs (DataStorePre (π.pc code 441) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 441) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 441) (.sib 4 none 0 (.d8 0x30)) 0x1f) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 149, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b152 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 236, RegMap.args (entryMap (live 152)) 55⟩)

@[cfg_block] noncomputable def b151 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 434) (xorR32R32Effect (π.pc code 434) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 434) (fun s => s.RIP = (π.pc code 434)) (xorR32R32Effect (π.pc code 434) 3 10 10) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 435) (cmpMImm8Effect (π.pc code 435) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 435) (ForAllInputs (DataLoadPre (π.pc code 435) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 435) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 435) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 219, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 152, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b150 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 431) (movR32M32Effect (π.pc code 431) 8 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 431) (ForAllInputs (DataLoadPre (π.pc code 431) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 431) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 431) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 432) (testR32R32Effect (π.pc code 432) 3 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 432) (fun s => s.RIP = (π.pc code 432)) (testR32R32Effect (π.pc code 432) 3 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 202, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 151, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b149 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 429) (cmpMImm8Effect (π.pc code 429) 5 32 (.sib 4 none 0 (.d8 0x14)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 429) (ForAllInputs (DataLoadPre (π.pc code 429) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 429) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 429) 5 32 (.sib 4 none 0 (.d8 0x14)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 177, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 150, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b148 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 427) (leaR32Effect (π.pc code 427) 5 0 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 427) (fun s => s.RIP = (π.pc code 427)) (leaR32Effect (π.pc code 427) 5 0 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 428) (ForAllInputs (DataStorePre (π.pc code 428) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 428) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 428) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 149, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b147 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 424) (cmpMImm8Effect (π.pc code 424) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x73) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 424) (ForAllInputs (DataLoadPre (π.pc code 424) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 424) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 424) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x73) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 425) (ForAllInputs (DataStorePre (π.pc code 425) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 425) + BitVec.ofNat 64 5)) 1)) (movM8Imm8Effect (π.pc code 425) (.sib 4 none 0 (.d8 0x50)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 58) ⟨.local 153, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 148, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b146 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 420) (leaR64Effect (π.pc code 420) 7 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 420) (fun s => s.RIP = (π.pc code 420)) (leaR64Effect (π.pc code 420) 7 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 421) (movR32Imm32Effect (π.pc code 421) 5 2 0x101) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 421) (fun s => s.RIP = (π.pc code 421)) (movR32Imm32Effect (π.pc code 421) 5 2 0x101) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 422) (movR32Imm32Effect (π.pc code 422) 5 6 0xffffffff) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 422) (fun s => s.RIP = (π.pc code 422)) (movR32Imm32Effect (π.pc code 422) 5 6 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 423) (callEffect (fun _ => (π.sym "memset")) (π.pc code 424)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 423) (ForAllInputs (DataPushPre (π.pc code 423))) (callEffect (fun _ => (π.sym "memset")) (π.pc code 424)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 424⟩) #v[]
    (.terminate (.call ⟨.fn "memset", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 61), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 147, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b145 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 416) (movR32M32LowEffect (π.pc code 416) 0 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 416) (ForAllInputs (DataLoadPre (π.pc code 416) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 416) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 416) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 417) (andR32Imm8Effect (π.pc code 417) 3 0 0xef) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 417) (fun s => s.RIP = (π.pc code 417)) (andR32Imm8Effect (π.pc code 417) 3 0 0xef) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 418) (cmpR32Imm8Effect (π.pc code 418) 3 0 0x63) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 418) (fun s => s.RIP = (π.pc code 418)) (cmpR32Imm8Effect (π.pc code 418) 3 0 0x63) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 154, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 146, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b144 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 72, RegMap.args (entryMap (live 144)) 55⟩)

@[cfg_block] noncomputable def b143 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 413) (testR32R32Effect (π.pc code 413) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 413) (fun s => s.RIP = (π.pc code 413)) (testR32R32Effect (π.pc code 413) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 106, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 144, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b142 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 411) (movR64R64Effect (π.pc code 411) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 411) (fun s => s.RIP = (π.pc code 411)) (movR64R64Effect (π.pc code 411) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 412) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 413)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 412) (ForAllInputs (DataPushPre (π.pc code 412))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 413)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 413⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 143, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b141 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 122, RegMap.args (entryMap (live 141)) 55⟩)

@[cfg_block] noncomputable def b140 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 408) (movR64R64Effect (π.pc code 408) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 408) (fun s => s.RIP = (π.pc code 408)) (movR64R64Effect (π.pc code 408) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 409) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 410)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 409) (ForAllInputs (DataPushPre (π.pc code 409))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 410)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 410⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 141, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b139 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 405) (movR64M64Effect (π.pc code 405) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 405) (ForAllInputs (DataLoadPre (π.pc code 405) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 405) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 405) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 406) (ForAllInputs (DataStorePre (π.pc code 406) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 406) + BitVec.ofNat 64 4)) 2)) (movM16R16Effect (π.pc code 406) 4 13 (.base 0 .none)) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 55]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b138 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 402) (movR64M64Effect (π.pc code 402) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 402) (ForAllInputs (DataLoadPre (π.pc code 402) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 402) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 402) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 403) (ForAllInputs (DataStorePre (π.pc code 403) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 403) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 403) 3 13 (.base 0 .none)) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 55]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b137 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 398) (leaR64Effect (π.pc code 398) 2 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 398) (fun s => s.RIP = (π.pc code 398)) (leaR64Effect (π.pc code 398) 2 (.rip (π.rel32 code 14))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 399) (movsxdR64M32Effect (π.pc code 399) 4 0 (.sib 2 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 399) (ForAllInputs (DataLoadPre (π.pc code 399) (fun s => AddrMode.addr (.sib 2 (some 0) 2 .none) s ((π.pc code 399) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 399) 4 0 (.sib 2 (some 0) 2 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 400) (addR64R64Effect (π.pc code 400) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 400) (fun s => s.RIP = (π.pc code 400)) (addR64R64Effect (π.pc code 400) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 401) (jmpR64Effect 0) (EffectPart.reads (.target) [.gpr 0] []) (.target)) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 401) (ForAllInputs (DataJmpRegPre (π.pc code 401) 0)) (jmpR64Effect 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.terminate (.switchBr ⟨61, by decide⟩ (VM.tableEdges π code [138, 139, 128, 134, 38] (RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63)))))))))))

@[cfg_block] noncomputable def b136 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 394) (movR32M32LowEffect (π.pc code 394) 0 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 394) (ForAllInputs (DataLoadPre (π.pc code 394) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 394) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 394) 0 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 395) (addR32Imm8Effect (π.pc code 395) 3 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 395) (fun s => s.RIP = (π.pc code 395)) (addR32Imm8Effect (π.pc code 395) 3 0 0x2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 396) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x5) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 396) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x5) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 396) (fun s => s.RIP = (π.pc code 396)) (cmpR32Imm8Effect (π.pc code 396) 3 0 0x5) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 38, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 137, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b135 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 392) (cmpMImm8Effect (π.pc code 392) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 392) (ForAllInputs (DataLoadPre (π.pc code 392) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 392) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 392) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 38, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 136, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b134 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 389) (movR64M64Effect (π.pc code 389) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 389) (ForAllInputs (DataLoadPre (π.pc code 389) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 389) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 389) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 390) (ForAllInputs (DataStorePre (π.pc code 390) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 390) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 390) 13 (.base 0 .none)) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 55]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b133 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 387) (cmpMImm8Effect (π.pc code 387) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 387) (ForAllInputs (DataLoadPre (π.pc code 387) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 387) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 387) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 38, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 134, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b132 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 382) (testR32R32Effect (π.pc code 382) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.out (π.pc code 382) (testR32R32Effect (π.pc code 382) 3 12 12) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 12] []) (.flag .SF)) #v[12, 12]
    (.letOp (n := 57) (.out (π.pc code 382) (testR32R32Effect (π.pc code 382) 3 12 12) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 12] []) (.flag .OF)) #v[12, 12]
    (.letOp (n := 58) (.exec (π.pc code 382) (fun s => s.RIP = (π.pc code 382)) (testR32R32Effect (π.pc code 382) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 59) (.out (π.pc code 383) (movR32Imm32Effect (π.pc code 383) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 383) (fun s => s.RIP = (π.pc code 383)) (movR32Imm32Effect (π.pc code 383) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 384) (ForAllInputs (DataStorePre (π.pc code 384) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 384) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 384) 8 (.sib 4 none 0 (.d8 0xc)) 0x63) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.out (π.pc code 385) (atFlags (condHolds 14) (cmovR32R32Effect (π.pc code 385) 4 12 0)) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 12))) #v[12, 59, 55, 56, 57]
    (.letOp (n := 63) (.exec (π.pc code 385) (fun s => s.RIP = (π.pc code 385)) (atFlags (condHolds 14) (cmovR32R32Effect (π.pc code 385) 4 12 0)) (Reg.operands [.gpr 12, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[12, 59, 55, 56, 57]
    (.terminate (.br ⟨.local 103, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 62), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b131 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 381) (ForAllInputs (DataStorePre (π.pc code 381) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 381) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 381) 8 (.sib 4 none 0 (.d8 0x14)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 132, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b130 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 378) (ForAllInputs (DataStorePre (π.pc code 378) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 378) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 378) 8 (.sib 4 none 0 (.d8 0x14)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 379) (movR64R64Effect (π.pc code 379) 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 379) (fun s => s.RIP = (π.pc code 379)) (movR64R64Effect (π.pc code 379) 14 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 132, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b129 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 375) (ForAllInputs (DataStorePre (π.pc code 375) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 375) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 375) 8 (.sib 4 none 0 (.d8 0x14)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 376) (movR64R64Effect (π.pc code 376) 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 376) (fun s => s.RIP = (π.pc code 376)) (movR64R64Effect (π.pc code 376) 14 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 132, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b128 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 372) (movR64M64Effect (π.pc code 372) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 372) (ForAllInputs (DataLoadPre (π.pc code 372) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 372) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 372) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 373) (ForAllInputs (DataStorePre (π.pc code 373) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 373) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 373) 13 (.base 0 .none)) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 55]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b127 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 369) (cmpMImm8Effect (π.pc code 369) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 369) (ForAllInputs (DataLoadPre (π.pc code 369) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 369) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 369) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 370) (movR64R64Effect (π.pc code 370) 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 370) (fun s => s.RIP = (π.pc code 370)) (movR64R64Effect (π.pc code 370) 14 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 38, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 57), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 128, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 57), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b126 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 365) (subR64M64Effect (π.pc code 365) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[0, 15]
    (.letOp (n := 56) (.exec (π.pc code 365) (ForAllInputs (DataLoadPre (π.pc code 365) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 365) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 365) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[0, 15]
    (.letOp (n := 57) (.out (π.pc code 366) (addR64M64Effect (π.pc code 366) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 366) (ForAllInputs (DataLoadPre (π.pc code 366) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 366) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 366) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.out (π.pc code 367) (addR64R64Effect (π.pc code 367) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 57]
    (.letOp (n := 60) (.exec (π.pc code 367) (fun s => s.RIP = (π.pc code 367)) (addR64R64Effect (π.pc code 367) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 57]
    (.terminate (.br ⟨.local 103, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b125 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 363) (subR64Imm8Effect (π.pc code 363) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 363) (fun s => s.RIP = (π.pc code 363)) (subR64Imm8Effect (π.pc code 363) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 364) (ForAllInputs (DataStorePre (π.pc code 364) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 364) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 364) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.terminate (.br ⟨.local 126, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b124 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 360) (cmpMImm8Effect (π.pc code 360) 8 64 (.base 15 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 15] []) (.flag .SF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 360) (ForAllInputs (DataLoadPre (π.pc code 360) (fun s => AddrMode.addr (.base 15 (.d32 0xc0)) s ((π.pc code 360) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 360) 8 64 (.base 15 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 361) (movR64M64Effect (π.pc code 361) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 361) (ForAllInputs (DataLoadPre (π.pc code 361) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 361) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 361) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 126, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 125, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b123 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 358) (cmpR32Imm8Effect (π.pc code 358) 3 0 0x20) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 358) (fun s => s.RIP = (π.pc code 358)) (cmpR32Imm8Effect (π.pc code 358) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 120, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 124, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b122 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 355) (leaR32Effect (π.pc code 355) 3 2 (.base 0 (.d8 0xf7))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 355) (fun s => s.RIP = (π.pc code 355)) (leaR32Effect (π.pc code 355) 3 2 (.base 0 (.d8 0xf7))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 356) (cmpR32Imm8Effect (π.pc code 356) 3 2 0x4) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 356) (cmpR32Imm8Effect (π.pc code 356) 3 2 0x4) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 356) (fun s => s.RIP = (π.pc code 356)) (cmpR32Imm8Effect (π.pc code 356) 3 2 0x4) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 120, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 123, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b121 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 352) (leaR64Effect (π.pc code 352) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 352) (fun s => s.RIP = (π.pc code 352)) (leaR64Effect (π.pc code 352) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 353) (ForAllInputs (DataStorePre (π.pc code 353) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 353) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 353) 2 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 58) (.out (π.pc code 354) (movzxR32M8Effect (π.pc code 354) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 354) (ForAllInputs (DataLoadPre (π.pc code 354) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 354) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 354) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 122, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b120 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 349) (movR64M64Effect (π.pc code 349) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 349) (ForAllInputs (DataLoadPre (π.pc code 349) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 349) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 349) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 350) (cmpR64M64Effect (π.pc code 350) 0 (.base 15 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 350) (ForAllInputs (DataLoadPre (π.pc code 350) (fun s => AddrMode.addr (.base 15 (.d32 0xb8)) s ((π.pc code 350) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 350) 0 (.base 15 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 140, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 121, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b119 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 347) (fun s => s.RIP = (π.pc code 347)) (fun _ => nopEffect (π.pc code 347) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.exec (π.pc code 348) (fun s => s.RIP = (π.pc code 348)) (fun _ => nopEffect (π.pc code 348) 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 120, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b118 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 344) (xorR32R32Effect (π.pc code 344) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 344) (fun s => s.RIP = (π.pc code 344)) (xorR32R32Effect (π.pc code 344) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 345) (movR64R64Effect (π.pc code 345) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 345) (fun s => s.RIP = (π.pc code 345)) (movR64R64Effect (π.pc code 345) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 346) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 347)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 346) (ForAllInputs (DataPushPre (π.pc code 346))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 347)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 347⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 119, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b117 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 341) (movzxR32R8Effect (π.pc code 341) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 341) (fun s => s.RIP = (π.pc code 341)) (movzxR32R8Effect (π.pc code 341) 3 0 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 342) (ForAllInputs (DataStorePre (π.pc code 342) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 342) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 342) 8 (.sib 4 none 0 (.d8 0x14)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 343) (ForAllInputs (DataStorePre (π.pc code 343) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 343) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 343) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 118, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b116 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 339) (cmpAlImm8Effect (π.pc code 339) 0x6e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 339) (fun s => s.RIP = (π.pc code 339)) (cmpAlImm8Effect (π.pc code 339) 0x6e) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 133, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 117, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b115 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 336) (orR32Imm8Effect (π.pc code 336) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 336) (fun s => s.RIP = (π.pc code 336)) (orR32Imm8Effect (π.pc code 336) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 337) (cmpAlImm8Effect (π.pc code 337) 0x63) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 337) (fun s => s.RIP = (π.pc code 337)) (cmpAlImm8Effect (π.pc code 337) 0x63) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 131, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 116, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b114 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 335) (movR64R64Effect (π.pc code 335) 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 335) (fun s => s.RIP = (π.pc code 335)) (movR64R64Effect (π.pc code 335) 14 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 115, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b113 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 331) (ForAllInputs (DataStorePre (π.pc code 331) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 331) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 331) 8 (.sib 4 none 0 (.d8 0x14)) 0x3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 332) (movzxR32M8Effect (π.pc code 332) 4 0 (.base 2 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 332) (ForAllInputs (DataLoadPre (π.pc code 332) (fun s => AddrMode.addr (.base 2 (.d8 0x2)) s ((π.pc code 332) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 332) 4 0 (.base 2 (.d8 0x2))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.out (π.pc code 333) (leaR64Effect (π.pc code 333) 14 (.base 2 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 333) (fun s => s.RIP = (π.pc code 333)) (leaR64Effect (π.pc code 333) 14 (.base 2 (.d8 0x2))) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 99, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b112 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 327) (ForAllInputs (DataStorePre (π.pc code 327) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 327) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 327) 8 (.sib 4 none 0 (.d8 0x14)) 0xfffffffe) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 328) (movzxR32M8Effect (π.pc code 328) 4 0 (.base 2 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 328) (ForAllInputs (DataLoadPre (π.pc code 328) (fun s => AddrMode.addr (.base 2 (.d8 0x2)) s ((π.pc code 328) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 328) 4 0 (.base 2 (.d8 0x2))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.out (π.pc code 329) (leaR64Effect (π.pc code 329) 14 (.base 2 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 329) (fun s => s.RIP = (π.pc code 329)) (leaR64Effect (π.pc code 329) 14 (.base 2 (.d8 0x2))) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 99, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 58), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b111 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 323) (movzxR32M8Effect (π.pc code 323) 4 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 323) (ForAllInputs (DataLoadPre (π.pc code 323) (fun s => AddrMode.addr (.base 2 (.d8 0x1)) s ((π.pc code 323) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 323) 4 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 324) (ForAllInputs (DataStorePre (π.pc code 324) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 324) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 324) 8 (.sib 4 none 0 (.d8 0x14)) 0xffffffff) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 325) (cmpAlImm8Effect (π.pc code 325) 0x68) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 325) (fun s => s.RIP = (π.pc code 325)) (cmpAlImm8Effect (π.pc code 325) 0x68) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 5)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 99, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 112, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b110 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 320) (ForAllInputs (DataStorePre (π.pc code 320) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 320) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 320) 8 (.sib 4 none 0 (.d8 0x14)) 0x3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 321) (movzxR32M8Effect (π.pc code 321) 4 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 321) (ForAllInputs (DataLoadPre (π.pc code 321) (fun s => AddrMode.addr (.base 2 (.d8 0x1)) s ((π.pc code 321) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 321) 4 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 99, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b109 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 316) (leaR64Effect (π.pc code 316) 2 (.rip (π.rel32 code 12))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 316) (fun s => s.RIP = (π.pc code 316)) (leaR64Effect (π.pc code 316) 2 (.rip (π.rel32 code 12))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 317) (movsxdR64M32Effect (π.pc code 317) 4 0 (.sib 2 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 317) (ForAllInputs (DataLoadPre (π.pc code 317) (fun s => AddrMode.addr (.sib 2 (some 0) 2 .none) s ((π.pc code 317) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 317) 4 0 (.sib 2 (some 0) 2 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 318) (addR64R64Effect (π.pc code 318) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 318) (fun s => s.RIP = (π.pc code 318)) (addR64R64Effect (π.pc code 318) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 319) (jmpR64Effect 0) (EffectPart.reads (.target) [.gpr 0] []) (.target)) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 319) (ForAllInputs (DataJmpRegPre (π.pc code 319) 0)) (jmpR64Effect 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.terminate (.switchBr ⟨61, by decide⟩ (VM.tableEdges π code [255, 268, 245, 145, 277, 285, 276] (RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63)))))))))))

@[cfg_block] noncomputable def b108 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 312) (movR32M32LowEffect (π.pc code 312) 0 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 312) (ForAllInputs (DataLoadPre (π.pc code 312) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 312) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 312) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 313) (subR32Imm8Effect (π.pc code 313) 3 0 0x41) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 313) (fun s => s.RIP = (π.pc code 313)) (subR32Imm8Effect (π.pc code 313) 3 0 0x41) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 314) (cmpR32Imm8Effect (π.pc code 314) 3 0 0x37) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 314) (cmpR32Imm8Effect (π.pc code 314) 3 0 0x37) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 314) (fun s => s.RIP = (π.pc code 314)) (cmpR32Imm8Effect (π.pc code 314) 3 0 0x37) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 268, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 109, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b107 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 311) (ForAllInputs (DataRmwPre (π.pc code 311) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 311) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 311) 5 64 (.base 15 (.d8 0x8)) 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.terminate (.br ⟨.local 108, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b106 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 309) (cmpMImm8Effect (π.pc code 309) 8 64 (.base 15 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 15] []) (.flag .SF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 309) (ForAllInputs (DataLoadPre (π.pc code 309) (fun s => AddrMode.addr (.base 15 (.d32 0xc0)) s ((π.pc code 309) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 309) 8 64 (.base 15 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 108, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 107, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b105 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 307) (addR64Imm8Effect (π.pc code 307) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 307) (fun s => s.RIP = (π.pc code 307)) (addR64Imm8Effect (π.pc code 307) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 308) (ForAllInputs (DataStorePre (π.pc code 308) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 308) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 308) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.terminate (.br ⟨.local 106, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b104 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 304) (movR64M64Effect (π.pc code 304) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 304) (ForAllInputs (DataLoadPre (π.pc code 304) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 304) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 304) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 305) (cmpR64M64Effect (π.pc code 305) 0 (.base 15 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 305) (ForAllInputs (DataLoadPre (π.pc code 305) (fun s => AddrMode.addr (.base 15 (.d32 0xb8)) s ((π.pc code 305) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 305) 0 (.base 15 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 142, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 105, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b103 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 299) (movsxdR64R32Effect (π.pc code 299) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 299) (fun s => s.RIP = (π.pc code 299)) (movsxdR64R32Effect (π.pc code 299) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 300) (movR64R64Effect (π.pc code 300) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 300) (fun s => s.RIP = (π.pc code 300)) (movR64R64Effect (π.pc code 300) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 301) (movR64R64Effect (π.pc code 301) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 301) (fun s => s.RIP = (π.pc code 301)) (movR64R64Effect (π.pc code 301) 6 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 302) (ForAllInputs (DataStorePre (π.pc code 302) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 302) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 302) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 62) (.out (π.pc code 303) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 304)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 303) (ForAllInputs (DataPushPre (π.pc code 303))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 304)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 304⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 104, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b102 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 297) (cmpMImm8Effect (π.pc code 297) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x5b) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 297) (ForAllInputs (DataLoadPre (π.pc code 297) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 297) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 297) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x5b) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 118, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 103, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b101 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 295) (cmpMImm8Effect (π.pc code 295) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x6e) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 295) (ForAllInputs (DataLoadPre (π.pc code 295) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 295) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 295) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x6e) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 135, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 102, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b100 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 291) (movzxR32R8Effect (π.pc code 291) 3 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (movzxR32R8Effect (π.pc code 291) 3 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 292) (ForAllInputs (DataStorePre (π.pc code 292) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 292) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 292) 1 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 58) (.out (π.pc code 293) (cmpAlImm8Effect (π.pc code 293) 0x63) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 293) (fun s => s.RIP = (π.pc code 293)) (cmpAlImm8Effect (π.pc code 293) 0x63) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 132, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 101, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b99 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 287) (movR32R32Effect (π.pc code 287) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 287) (fun s => s.RIP = (π.pc code 287)) (movR32R32Effect (π.pc code 287) 2 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 288) (andR32Imm8Effect (π.pc code 288) 3 2 0x2f) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 288) (fun s => s.RIP = (π.pc code 288)) (andR32Imm8Effect (π.pc code 288) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 289) (cmpR8Imm8Effect (π.pc code 289) 3 2 0x3) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (cmpR8Imm8Effect (π.pc code 289) 3 2 0x3) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 115, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 100, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b98 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 285) (ForAllInputs (DataStorePre (π.pc code 285) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 285) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 285) 8 (.sib 4 none 0 (.d8 0x14)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 286) (movzxR32M8Effect (π.pc code 286) 4 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 286) (ForAllInputs (DataLoadPre (π.pc code 286) (fun s => AddrMode.addr (.base 2 (.d8 0x1)) s ((π.pc code 286) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 286) 4 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 99, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b97 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 283) (cmpM8Imm8Effect (π.pc code 283) 4 (.base 2 (.d8 0x1)) 0x6c) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 283) (ForAllInputs (DataLoadPre (π.pc code 283) (fun s => AddrMode.addr (.base 2 (.d8 0x1)) s ((π.pc code 283) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 283) 4 (.base 2 (.d8 0x1)) 0x6c) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 113, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 98, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b96 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 281) (andR32Imm8Effect (π.pc code 281) 3 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.out (π.pc code 281) (andR32Imm8Effect (π.pc code 281) 3 1 0x1) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 281) (fun s => s.RIP = (π.pc code 281)) (andR32Imm8Effect (π.pc code 281) 3 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 72, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 97, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b95 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 279) (testR8Imm8NoRexEffect (π.pc code 279) 3 5 0x41) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (testR8Imm8NoRexEffect (π.pc code 279) 3 5 0x41) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 98, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 96, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b94 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 274) (movR32Imm32Effect (π.pc code 274) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 274) (fun s => s.RIP = (π.pc code 274)) (movR32Imm32Effect (π.pc code 274) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 275) (shlR64ClEffect (π.pc code 275) 3 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 275) (fun s => s.RIP = (π.pc code 275)) (shlR64ClEffect (π.pc code 275) 3 6) (Reg.operands [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 276) (movR64R64Effect (π.pc code 276) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 276) (fun s => s.RIP = (π.pc code 276)) (movR64R64Effect (π.pc code 276) 1 6) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 277) (testR32Imm32Effect (π.pc code 277) 6 6 0x129c) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 277) (fun s => s.RIP = (π.pc code 277)) (testR32Imm32Effect (π.pc code 277) 6 6 0x129c) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 86, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 95, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b93 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 271) (leaR32Effect (π.pc code 271) 3 1 (.base 0 (.d8 0x94))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 271) (fun s => s.RIP = (π.pc code 271)) (leaR32Effect (π.pc code 271) 3 1 (.base 0 (.d8 0x94))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 272) (cmpR8Imm8Effect (π.pc code 272) 3 1 0xe) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 272) (cmpR8Imm8Effect (π.pc code 272) 3 1 0xe) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 272) (fun s => s.RIP = (π.pc code 272)) (cmpR8Imm8Effect (π.pc code 272) 3 1 0xe) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 72, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 94, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b92 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 269) (ForAllInputs (DataStorePre (π.pc code 269) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 269) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 269) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.terminate (.br ⟨.local 87, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b91 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 266) (leaR32Effect (π.pc code 266) 3 1 (.base 0 (.d8 0xbb))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 266) (fun s => s.RIP = (π.pc code 266)) (leaR32Effect (π.pc code 266) 3 1 (.base 0 (.d8 0xbb))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 267) (cmpR8Imm8Effect (π.pc code 267) 3 1 0x2) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 267) (cmpR8Imm8Effect (π.pc code 267) 3 1 0x2) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (cmpR8Imm8Effect (π.pc code 267) 3 1 0x2) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 72, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 92, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b90 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 262) (ForAllInputs (DataStorePre (π.pc code 262) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 262) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 262) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 56) (.out (π.pc code 263) (movR64R64Effect (π.pc code 263) 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 263) (fun s => s.RIP = (π.pc code 263)) (movR64R64Effect (π.pc code 263) 14 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 264) (ForAllInputs (DataStorePre (π.pc code 264) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 264) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 264) 8 (.sib 4 none 0 (.d8 0x14)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 102, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b89 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 260) (cmpAlImm8Effect (π.pc code 260) 0x63) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (cmpAlImm8Effect (π.pc code 260) 0x63) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 130, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 90, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b88 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 256) (movR32R32Effect (π.pc code 256) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 256) (fun s => s.RIP = (π.pc code 256)) (movR32R32Effect (π.pc code 256) 2 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 257) (andR32Imm8Effect (π.pc code 257) 3 1 0x2f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 257) (fun s => s.RIP = (π.pc code 257)) (andR32Imm8Effect (π.pc code 257) 3 1 0x2f) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 258) (cmpR8Imm8Effect (π.pc code 258) 3 1 0x3) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 258) (fun s => s.RIP = (π.pc code 258)) (cmpR8Imm8Effect (π.pc code 258) 3 1 0x3) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 114, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 89, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b87 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 253) (ForAllInputs (DataStorePre (π.pc code 253) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 253) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 253) 8 (.sib 4 none 0 (.d8 0x14)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 254) (movR64R64Effect (π.pc code 254) 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 254) (fun s => s.RIP = (π.pc code 254)) (movR64R64Effect (π.pc code 254) 14 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 118, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b86 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 249) (movzxR32R8Effect (π.pc code 249) 3 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 249) (fun s => s.RIP = (π.pc code 249)) (movzxR32R8Effect (π.pc code 249) 3 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 250) (ForAllInputs (DataStorePre (π.pc code 250) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 250) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 250) 7 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 58) (.out (π.pc code 251) (cmpAlImm8Effect (π.pc code 251) 0x6e) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 251) (fun s => s.RIP = (π.pc code 251)) (cmpAlImm8Effect (π.pc code 251) 0x6e) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 127, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 87, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b85 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 245) (ForAllInputs (DataStorePre (π.pc code 245) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 245) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 245) 8 (.sib 4 none 0 (.d8 0xc)) 0x41) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 246) (movR64R64Effect (π.pc code 246) 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 246) (fun s => s.RIP = (π.pc code 246)) (movR64R64Effect (π.pc code 246) 14 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 247) (ForAllInputs (DataStorePre (π.pc code 247) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 247) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 247) 8 (.sib 4 none 0 (.d8 0x14)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 118, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b84 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 243) (cmpAlImm8Effect (π.pc code 243) 0x41) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 243) (fun s => s.RIP = (π.pc code 243)) (cmpAlImm8Effect (π.pc code 243) 0x41) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 72, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 85, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b83 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 7)) #v[16, 19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 91, RegMap.args (entryMap (live 83)) 56⟩ ⟨.local 84, RegMap.args (entryMap (live 83)) 56⟩))

@[cfg_block] noncomputable def b82 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 240) (cmpAlImm8Effect (π.pc code 240) 0x43) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 240) (cmpAlImm8Effect (π.pc code 240) 0x43) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (cmpAlImm8Effect (π.pc code 240) 0x43) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 129, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 83, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b81 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 7)) #v[16, 19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 72, RegMap.args (entryMap (live 81)) 56⟩ ⟨.local 82, RegMap.args (entryMap (live 81)) 56⟩))

@[cfg_block] noncomputable def b80 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 236) (ForAllInputs (DataStorePre (π.pc code 236) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 236) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 236) 8 (.sib 4 none 0 (.d8 0x14)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 237) (movzxR32M8Effect (π.pc code 237) 4 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 237) (ForAllInputs (DataLoadPre (π.pc code 237) (fun s => AddrMode.addr (.base 2 (.d8 0x1)) s ((π.pc code 237) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 237) 4 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 99, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b79 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 234) (cmpAlImm8Effect (π.pc code 234) 0x4c) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 234) (cmpAlImm8Effect (π.pc code 234) 0x4c) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (cmpAlImm8Effect (π.pc code 234) 0x4c) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 5)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 81, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 80, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b78 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 224) (ForAllInputs (DataStorePre (π.pc code 224) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 224) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 224) (.sib 4 none 0 (.d8 0x20)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 225) (xorR32R32Effect (π.pc code 225) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 225) (fun s => s.RIP = (π.pc code 225)) (xorR32R32Effect (π.pc code 225) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 226) (cmpMImm8Effect (π.pc code 226) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 226) (ForAllInputs (DataLoadPre (π.pc code 226) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 226) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 226) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 227) (ForAllInputs (DataStorePre (π.pc code 227) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 227) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 227) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 228) (atFlags (condHolds 5) (setccR8Effect (π.pc code 228) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[56, 58]
    (.letOp (n := 62) (.exec (π.pc code 228) (fun s => s.RIP = (π.pc code 228)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 228) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[56, 58]
    (.letOp (n := 63) (.exec (π.pc code 229) (ForAllInputs (DataStorePre (π.pc code 229) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 229) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 229) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 64) (.out (π.pc code 230) (movzxR32M8Effect (π.pc code 230) 4 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 65) (.exec (π.pc code 230) (ForAllInputs (DataLoadPre (π.pc code 230) (fun s => AddrMode.addr (.base 2 (.d8 0x1)) s ((π.pc code 230) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 230) 4 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 66) (.out (π.pc code 231) (movR64R64Effect (π.pc code 231) 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 9] []) (.reg (.gpr 2))) #v[9]
    (.letOp (n := 67) (.exec (π.pc code 231) (fun s => s.RIP = (π.pc code 231)) (movR64R64Effect (π.pc code 231) 2 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 68) (.out (π.pc code 232) (leaR64Effect (π.pc code 232) 9 (.base 9 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[9]
    (.letOp (n := 69) (.exec (π.pc code 232) (fun s => s.RIP = (π.pc code 232)) (leaR64Effect (π.pc code 232) 9 (.base 9 (.d8 0x1))) (Reg.operands [.gpr 9] [])) #v[9]
    (.terminate (.br ⟨.local 67, RegMap.args [(0, 64), (1, 1), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 68), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b77 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 22, RegMap.args (entryMap (live 77)) 55⟩)

@[cfg_block] noncomputable def b76 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 221) (movR64M64Effect (π.pc code 221) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 221) (ForAllInputs (DataLoadPre (π.pc code 221) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 221) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 221) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 222) (callEffect (fun _ => (π.sym "free")) (π.pc code 223)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 222) (ForAllInputs (DataPushPre (π.pc code 222))) (callEffect (fun _ => (π.sym "free")) (π.pc code 223)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 223⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 77, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b75 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 219) (movR64M64Effect (π.pc code 219) 7 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 219) (ForAllInputs (DataLoadPre (π.pc code 219) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 219) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 219) 7 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 220) (callEffect (fun _ => (π.sym "free")) (π.pc code 221)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 220) (ForAllInputs (DataPushPre (π.pc code 220))) (callEffect (fun _ => (π.sym "free")) (π.pc code 221)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 221⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 76, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b74 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 216) (movR32M32LowEffect (π.pc code 216) 1 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 216) (ForAllInputs (DataLoadPre (π.pc code 216) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 216) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 216) 1 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 217) (testR32R32Effect (π.pc code 217) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (testR32R32Effect (π.pc code 217) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 22, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 75, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b73 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 215)

@[cfg_block] noncomputable def b72 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 211) (testR32R32Effect (π.pc code 211) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 211) (fun s => s.RIP = (π.pc code 211)) (testR32R32Effect (π.pc code 211) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.out (π.pc code 212) (movR32Imm32Effect (π.pc code 212) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (movR32Imm32Effect (π.pc code 212) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 213) (atFlags (condHolds 4) (cmovR32R32Effect (π.pc code 213) 3 5 0)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 5))) #v[5, 57, 55]
    (.letOp (n := 60) (.exec (π.pc code 213) (fun s => s.RIP = (π.pc code 213)) (atFlags (condHolds 4) (cmovR32R32Effect (π.pc code 213) 3 5 0)) (Reg.operands [.gpr 5, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[5, 57, 55]
    (.terminate (.br ⟨.local 74, RegMap.args [(0, 57), (2, 2), (3, 3), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 209) (cmpAlImm8Effect (π.pc code 209) 0x68) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (cmpAlImm8Effect (π.pc code 209) 0x68) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 111, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 72, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 207) (cmpAlImm8Effect (π.pc code 207) 0x6a) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (cmpAlImm8Effect (π.pc code 207) 0x6a) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 110, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 71, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 202) (leaR32Effect (π.pc code 202) 3 1 (.base 0 (.d8 0xad))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (leaR32Effect (π.pc code 202) 3 1 (.base 0 (.d8 0xad))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 203) (movR32Imm32Effect (π.pc code 203) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (movR32Imm32Effect (π.pc code 203) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 204) (shlR64ClEffect (π.pc code 204) 3 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 204) (fun s => s.RIP = (π.pc code 204)) (shlR64ClEffect (π.pc code 204) 3 6) (Reg.operands [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 205) (testR32Imm32Effect (π.pc code 205) 6 6 0x5f4121) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (testR32Imm32Effect (π.pc code 205) 6 6 0x5f4121) (Reg.operands [.gpr 6] [])) #v[59]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 88, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 70, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b68 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 200) (cmpAlImm8Effect (π.pc code 200) 0x52) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 200) (cmpAlImm8Effect (π.pc code 200) 0x52) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (cmpAlImm8Effect (π.pc code 200) 0x52) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 79, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 69, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 197) (movR64R64Effect (π.pc code 197) 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 9] []) (.reg (.gpr 14))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (movR64R64Effect (π.pc code 197) 14 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 198) (cmpAlImm8Effect (π.pc code 198) 0x6a) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 58) (.out (π.pc code 198) (cmpAlImm8Effect (π.pc code 198) 0x6a) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (cmpAlImm8Effect (π.pc code 198) 0x6a) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 93, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 68, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 194) (ForAllInputs (DataStorePre (π.pc code 194) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 194) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 194) 8 (.sib 4 none 0 (.d8 0x10)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.out (π.pc code 195) (cmpAlImm8Effect (π.pc code 195) 0x6d) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (cmpAlImm8Effect (π.pc code 195) 0x6d) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 78, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 67, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 190) (leaR32Effect (π.pc code 190) 3 1 (.base 6 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (leaR32Effect (π.pc code 190) 3 1 (.base 6 (.d8 0xd0))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 191) (leaR64Effect (π.pc code 191) 9 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 2] []) (.reg (.gpr 9))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (leaR64Effect (π.pc code 191) 9 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 192) (cmpR32Imm8Effect (π.pc code 192) 3 1 0x9) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[55]
    (.letOp (n := 60) (.out (π.pc code 192) (cmpR32Imm8Effect (π.pc code 192) 3 1 0x9) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (cmpR32Imm8Effect (π.pc code 192) 3 1 0x9) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 64, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 66, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 185) (leaR32Effect (π.pc code 185) 4 0 (.sib 12 (some 12) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12, .gpr 12] []) (.reg (.gpr 0))) #v[12, 12]
    (.letOp (n := 56) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (leaR32Effect (π.pc code 185) 4 0 (.sib 12 (some 12) 2 .none)) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 57) (.out (π.pc code 186) (leaR32Effect (π.pc code 186) 5 12 (.sib 6 (some 0) 1 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6, .gpr 0] []) (.reg (.gpr 12))) #v[6, 55]
    (.letOp (n := 58) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (leaR32Effect (π.pc code 186) 5 12 (.sib 6 (some 0) 1 (.d8 0xd0))) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 55]
    (.letOp (n := 59) (.out (π.pc code 187) (movzxR32M8Effect (π.pc code 187) 4 6 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 187) (ForAllInputs (DataLoadPre (π.pc code 187) (fun s => AddrMode.addr (.base 2 (.d8 0x1)) s ((π.pc code 187) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 187) 4 6 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 188) (movR64R64Effect (π.pc code 188) 2 9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 9] []) (.reg (.gpr 2))) #v[9]
    (.letOp (n := 62) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (movR64R64Effect (π.pc code 188) 2 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 63) (.out (π.pc code 189) (movR32R32Effect (π.pc code 189) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (movR32R32Effect (π.pc code 189) 2 0 6) (Reg.operands [.gpr 6] [])) #v[59]
    (.terminate (.br ⟨.local 65, RegMap.args [(0, 63), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 181) (movR64M64Effect (π.pc code 181) 7 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 181) (ForAllInputs (DataLoadPre (π.pc code 181) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 181) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 181) 7 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 182) (leaR64Effect (π.pc code 182) 2 (.base 7 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (leaR64Effect (π.pc code 182) 2 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 183) (ForAllInputs (DataStorePre (π.pc code 183) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 183) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 183) 2 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[57, 3]
    (.terminate (.br ⟨.local 58, RegMap.args [(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 176) (movzxR32M8Effect (π.pc code 176) 6 6 (.sib 12 none 0 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 176) (ForAllInputs (DataLoadPre (π.pc code 176) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x3)) s ((π.pc code 176) + BitVec.ofNat 64 6)) 1)) (movzxR32M8Effect (π.pc code 176) 6 6 (.sib 12 none 0 (.d8 0x3))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 177) (leaR64Effect (π.pc code 177) 2 (.sib 12 none 0 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (leaR64Effect (π.pc code 177) 2 (.sib 12 none 0 (.d8 0x3))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.exec (π.pc code 178) (ForAllInputs (DataStorePre (π.pc code 178) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 178) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 178) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 60) (.out (π.pc code 179) (movR32R32Effect (π.pc code 179) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (movR32R32Effect (π.pc code 179) 2 0 6) (Reg.operands [.gpr 6] [])) #v[55]
    (.terminate (.br ⟨.local 59, RegMap.args [(0, 60), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 173) (movR32R32Effect (π.pc code 173) 2 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 173) (fun s => s.RIP = (π.pc code 173)) (movR32R32Effect (π.pc code 173) 2 6 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 174) (movR64R64Effect (π.pc code 174) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (movR64R64Effect (π.pc code 174) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 175) (callEffect (fun _ => (π.sym "arg_n")) (π.pc code 176)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 175) (ForAllInputs (DataPushPre (π.pc code 175))) (callEffect (fun _ => (π.sym "arg_n")) (π.pc code 176)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 176⟩) #v[]
    (.terminate (.call ⟨.fn "arg_n", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 62, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 168) (movzxR32M8Effect (π.pc code 168) 6 6 (.sib 12 none 0 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 168) (ForAllInputs (DataLoadPre (π.pc code 168) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x2)) s ((π.pc code 168) + BitVec.ofNat 64 6)) 1)) (movzxR32M8Effect (π.pc code 168) 6 6 (.sib 12 none 0 (.d8 0x2))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 169) (ForAllInputs (DataStorePre (π.pc code 169) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 169) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 169) (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 170) (leaR64Effect (π.pc code 170) 2 (.sib 12 none 0 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 59) (.exec (π.pc code 170) (fun s => s.RIP = (π.pc code 170)) (leaR64Effect (π.pc code 170) 2 (.sib 12 none 0 (.d8 0x2))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 60) (.out (π.pc code 171) (movR32R32Effect (π.pc code 171) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (movR32R32Effect (π.pc code 171) 2 0 6) (Reg.operands [.gpr 6] [])) #v[55]
    (.terminate (.br ⟨.local 59, RegMap.args [(0, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 166) (xorR32R32Effect (π.pc code 166) 3 12 12) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (xorR32R32Effect (π.pc code 166) 3 12 12) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 65, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 55), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 163) (movR64M64Effect (π.pc code 163) 1 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 163) (ForAllInputs (DataLoadPre (π.pc code 163) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 163) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 163) 1 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 164) (leaR64Effect (π.pc code 164) 2 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (leaR64Effect (π.pc code 164) 2 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.exec (π.pc code 165) (ForAllInputs (DataStorePre (π.pc code 165) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 165) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 165) 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 1, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 59, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 159) (movR32R32Effect (π.pc code 159) 2 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movR32R32Effect (π.pc code 159) 2 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 160) (addR32Imm8Effect (π.pc code 160) 3 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (addR32Imm8Effect (π.pc code 160) 3 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 161) (addR64M64Effect (π.pc code 161) 7 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 3] []) (.reg (.gpr 7))) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 161) (ForAllInputs (DataLoadPre (π.pc code 161) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 161) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 161) 7 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 61) (.exec (π.pc code 162) (ForAllInputs (DataStorePre (π.pc code 162) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 162) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 162) 2 (.base 3 .none)) (Reg.operands [.gpr 2, .gpr 3] [])) #v[57, 3]
    (.terminate (.br ⟨.local 58, RegMap.args [(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 156) (movR32M32LowEffect (π.pc code 156) 2 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 156) (ForAllInputs (DataLoadPre (π.pc code 156) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 156) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 156) 2 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 157) (cmpR32Imm8Effect (π.pc code 157) 3 2 0x2f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 157) (cmpR32Imm8Effect (π.pc code 157) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (cmpR32Imm8Effect (π.pc code 157) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 63, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 57, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 154) (cmpM8Imm8Effect (π.pc code 154) 6 (.sib 12 none 0 (.d8 0x2)) 0x24) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 154) (ForAllInputs (DataLoadPre (π.pc code 154) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x2)) s ((π.pc code 154) + BitVec.ofNat 64 6)) 1)) (cmpM8Imm8Effect (π.pc code 154) 6 (.sib 12 none 0 (.d8 0x2)) 0x24) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 61, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 56, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 150) (movzxR32R8Effect (π.pc code 150) 3 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (movzxR32R8Effect (π.pc code 150) 3 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 151) (leaR32Effect (π.pc code 151) 3 2 (.base 6 (.d8 0xd0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (leaR32Effect (π.pc code 151) 3 2 (.base 6 (.d8 0xd0))) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 152) (cmpR32Imm8Effect (π.pc code 152) 3 2 0x9) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 152) (cmpR32Imm8Effect (π.pc code 152) 3 2 0x9) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (cmpR32Imm8Effect (π.pc code 152) 3 2 0x9) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 56, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 55, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 148) (cmpAlImm8Effect (π.pc code 148) 0x2a) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (cmpAlImm8Effect (π.pc code 148) 0x2a) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 60, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 54, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 142) (movR64M64Effect (π.pc code 142) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 142) (ForAllInputs (DataLoadPre (π.pc code 142) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 142) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 142) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 143) (subR64M64Effect (π.pc code 143) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 143) (ForAllInputs (DataLoadPre (π.pc code 143) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 143) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 143) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.out (π.pc code 144) (movR64R64Effect (π.pc code 144) 14 12) (EffectPart.reads (.reg (.gpr 14)) [.gpr 12] []) (.reg (.gpr 14))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (movR64R64Effect (π.pc code 144) 14 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 145) (addR64M64Effect (π.pc code 145) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[57, 15]
    (.letOp (n := 62) (.exec (π.pc code 145) (ForAllInputs (DataLoadPre (π.pc code 145) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 145) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 145) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[57, 15]
    (.letOp (n := 63) (.out (π.pc code 146) (addR64R64Effect (π.pc code 146) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 61]
    (.letOp (n := 64) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (addR64R64Effect (π.pc code 146) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 61]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 140) (movzxR32M8Effect (π.pc code 140) 5 2 (.sib 12 none 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 140) (ForAllInputs (DataLoadPre (π.pc code 140) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 140) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 140) 5 2 (.sib 12 none 0 .none)) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 138) (movR64R64Effect (π.pc code 138) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (movR64R64Effect (π.pc code 138) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 139) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 140)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 139) (ForAllInputs (DataPushPre (π.pc code 139))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 140)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 140⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 51, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 135) (movzxR32M8Effect (π.pc code 135) 6 2 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 135) (ForAllInputs (DataLoadPre (π.pc code 135) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x1)) s ((π.pc code 135) + BitVec.ofNat 64 6)) 1)) (movzxR32M8Effect (π.pc code 135) 6 2 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 136) (movR64R64Effect (π.pc code 136) 12 14) (EffectPart.reads (.reg (.gpr 12)) [.gpr 14] []) (.reg (.gpr 12))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (movR64R64Effect (π.pc code 136) 12 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 133) (cmpR32Imm8Effect (π.pc code 133) 3 0 0x20) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (cmpR32Imm8Effect (π.pc code 133) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 49, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 130) (leaR32Effect (π.pc code 130) 3 2 (.base 0 (.d8 0xf7))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (leaR32Effect (π.pc code 130) 3 2 (.base 0 (.d8 0xf7))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 131) (cmpR32Imm8Effect (π.pc code 131) 3 2 0x4) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 131) (cmpR32Imm8Effect (π.pc code 131) 3 2 0x4) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (cmpR32Imm8Effect (π.pc code 131) 3 2 0x4) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 48, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 127) (leaR64Effect (π.pc code 127) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (leaR64Effect (π.pc code 127) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 128) (ForAllInputs (DataStorePre (π.pc code 128) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 128) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 128) 2 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 58) (.out (π.pc code 129) (movzxR32M8Effect (π.pc code 129) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 129) (ForAllInputs (DataLoadPre (π.pc code 129) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 129) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 129) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 47, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 125) (cmpR64M64Effect (π.pc code 125) 0 (.base 15 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[0, 15]
    (.letOp (n := 56) (.exec (π.pc code 125) (ForAllInputs (DataLoadPre (π.pc code 125) (fun s => AddrMode.addr (.base 15 (.d32 0xb8)) s ((π.pc code 125) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 125) 0 (.base 15 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[0, 15]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 42, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 124) (movR64M64Effect (π.pc code 124) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 124) (ForAllInputs (DataLoadPre (π.pc code 124) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 124) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 124) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.terminate (.br ⟨.local 45, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b43 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 47, RegMap.args (entryMap (live 43)) 55⟩)

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 121) (movR64R64Effect (π.pc code 121) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (movR64R64Effect (π.pc code 121) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 122) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 123)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 122) (ForAllInputs (DataPushPre (π.pc code 122))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 123)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 123⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 43, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 119) (leaR64Effect (π.pc code 119) 14 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 12] []) (.reg (.gpr 14))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (leaR64Effect (π.pc code 119) 14 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b40 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 33, RegMap.args (entryMap (live 40)) 55⟩)

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (movR64R64Effect (π.pc code 116) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (movR64R64Effect (π.pc code 116) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 117) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 118)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 117) (ForAllInputs (DataPushPre (π.pc code 117))) (callEffect (fun _ => (π.sym "__shgetc")) (π.pc code 118)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 118⟩) #v[]
    (.terminate (.call ⟨.fn "__shgetc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 40, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 114) (leaR64Effect (π.pc code 114) 12 (.base 14 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 14] []) (.reg (.gpr 12))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (leaR64Effect (π.pc code 114) 12 (.base 14 (.d8 0x1))) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 9, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (subR64M64Effect (π.pc code 111) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[0, 15]
    (.letOp (n := 56) (.exec (π.pc code 111) (ForAllInputs (DataLoadPre (π.pc code 111) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 111) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 111) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[0, 15]
    (.letOp (n := 57) (.out (π.pc code 112) (addR64M64Effect (π.pc code 112) 0 (.base 15 (.d32 0xc8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 112) (ForAllInputs (DataLoadPre (π.pc code 112) (fun s => AddrMode.addr (.base 15 (.d32 0xc8)) s ((π.pc code 112) + BitVec.ofNat 64 7)) 8)) (addR64M64Effect (π.pc code 112) 0 (.base 15 (.d32 0xc8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.out (π.pc code 113) (addR64R64Effect (π.pc code 113) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[13, 57]
    (.letOp (n := 60) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (addR64R64Effect (π.pc code 113) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 57]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 109) (subR64Imm8Effect (π.pc code 109) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (subR64Imm8Effect (π.pc code 109) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 110) (ForAllInputs (DataStorePre (π.pc code 110) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 110) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 110) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.terminate (.br ⟨.local 37, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (cmpMImm8Effect (π.pc code 106) 8 64 (.base 15 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 15] []) (.flag .SF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 106) (ForAllInputs (DataLoadPre (π.pc code 106) (fun s => AddrMode.addr (.base 15 (.d32 0xc0)) s ((π.pc code 106) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 106) 8 64 (.base 15 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 107) (movR64M64Effect (π.pc code 107) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 107) (ForAllInputs (DataLoadPre (π.pc code 107) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 107) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 107) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 37, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 36, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 104) (cmpR32Imm8Effect (π.pc code 104) 3 0 0x20) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (cmpR32Imm8Effect (π.pc code 104) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 101) (leaR32Effect (π.pc code 101) 3 2 (.base 0 (.d8 0xf7))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (leaR32Effect (π.pc code 101) 3 2 (.base 0 (.d8 0xf7))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 102) (cmpR32Imm8Effect (π.pc code 102) 3 2 0x4) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 102) (cmpR32Imm8Effect (π.pc code 102) 3 2 0x4) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (cmpR32Imm8Effect (π.pc code 102) 3 2 0x4) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 98) (leaR64Effect (π.pc code 98) 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (leaR64Effect (π.pc code 98) 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 99) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 99) 2 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 58) (.out (π.pc code 100) (movzxR32M8Effect (π.pc code 100) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 100) (ForAllInputs (DataLoadPre (π.pc code 100) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 100) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 100) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 33, RegMap.args [(0, 58), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (movR64M64Effect (π.pc code 95) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 95) (ForAllInputs (DataLoadPre (π.pc code 95) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 95) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 95) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 96) (cmpR64M64Effect (π.pc code 96) 0 (.base 15 (.d32 0xb8))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 96) (ForAllInputs (DataLoadPre (π.pc code 96) (fun s => AddrMode.addr (.base 15 (.d32 0xb8)) s ((π.pc code 96) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 96) 0 (.base 15 (.d32 0xb8))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 39, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 32, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (fun _ => nopEffect (π.pc code 92) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (fun _ => nopEffect (π.pc code 93) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (fun _ => nopEffect (π.pc code 94) 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 31, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (xorR32R32Effect (π.pc code 89) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (xorR32R32Effect (π.pc code 89) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 90) (movR64R64Effect (π.pc code 90) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movR64R64Effect (π.pc code 90) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 91) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 92)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 91) (ForAllInputs (DataPushPre (π.pc code 91))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 92)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 92⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 30, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 87) (cmpR8Imm8Effect (π.pc code 87) 3 2 0x20) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (cmpR8Imm8Effect (π.pc code 87) 3 2 0x20) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 80) (movzxR32M8Effect (π.pc code 80) 6 0 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 80) (ForAllInputs (DataLoadPre (π.pc code 80) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x1)) s ((π.pc code 80) + BitVec.ofNat 64 6)) 1)) (movzxR32M8Effect (π.pc code 80) 6 0 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 81) (movR64R64Effect (π.pc code 81) 14 12) (EffectPart.reads (.reg (.gpr 14)) [.gpr 12] []) (.reg (.gpr 14))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movR64R64Effect (π.pc code 81) 14 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 82) (leaR64Effect (π.pc code 82) 12 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (leaR64Effect (π.pc code 82) 12 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 83) (movR32R32Effect (π.pc code 83) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR32R32Effect (π.pc code 83) 2 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 84) (subR32Imm8Effect (π.pc code 84) 3 0 0x9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (subR32Imm8Effect (π.pc code 84) 3 0 0x9) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 85) (cmpR32Imm8Effect (π.pc code 85) 3 0 0x4) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[63]
    (.letOp (n := 66) (.out (π.pc code 85) (cmpR32Imm8Effect (π.pc code 85) 3 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (cmpR32Imm8Effect (π.pc code 85) 3 0 0x4) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 68) (.pure (condOp 6)) #v[65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 27, RegMap.args [(0, 63), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 57), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 28, RegMap.args [(0, 63), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 57), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b26 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 8, RegMap.args (entryMap (live 26)) 55⟩)

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (cmpMImm8Effect (π.pc code 77) 5 64 (.base 15 (.d8 0x8)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 77) (ForAllInputs (DataLoadPre (π.pc code 77) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 77) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 77) 5 64 (.base 15 (.d8 0x8)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 26, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (movR64R64Effect (π.pc code 74) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movR64R64Effect (π.pc code 74) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 75) (movR32Imm32Effect (π.pc code 75) 5 5 0xffffffff) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (movR32Imm32Effect (π.pc code 75) 5 5 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 76) (callEffect (fun _ => (π.sym "__toread")) (π.pc code 77)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 76) (ForAllInputs (DataPushPre (π.pc code 76))) (callEffect (fun _ => (π.sym "__toread")) (π.pc code 77)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 77⟩) #v[]
    (.terminate (.call ⟨.fn "__toread", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 57), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 25, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (addR64Imm32Effect (π.pc code 65) 4 0x168) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (addR64Imm32Effect (π.pc code 65) 4 0x168) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 66) (movR32R32Effect (π.pc code 66) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (movR32R32Effect (π.pc code 66) 2 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 67) (popR64Effect (π.pc code 67) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 67) (popR64Effect (π.pc code 67) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 67) (ForAllInputs (DataPopPre (π.pc code 67))) (popR64Effect (π.pc code 67) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 68) (popR64Effect (π.pc code 68) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 68) (popR64Effect (π.pc code 68) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 68) (ForAllInputs (DataPopPre (π.pc code 68))) (popR64Effect (π.pc code 68) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 69) (popR64Effect (π.pc code 69) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 69) (popR64Effect (π.pc code 69) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 69) (ForAllInputs (DataPopPre (π.pc code 69))) (popR64Effect (π.pc code 69) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 70) (popR64Effect (π.pc code 70) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 70) (popR64Effect (π.pc code 70) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 70) (ForAllInputs (DataPopPre (π.pc code 70))) (popR64Effect (π.pc code 70) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 71) (popR64Effect (π.pc code 71) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 71) (popR64Effect (π.pc code 71) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 71) (ForAllInputs (DataPopPre (π.pc code 71))) (popR64Effect (π.pc code 71) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 72) (popR64Effect (π.pc code 72) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 72) (popR64Effect (π.pc code 72) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 72) (ForAllInputs (DataPopPre (π.pc code 72))) (popR64Effect (π.pc code 72) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.letOp (n := 77) (.out (π.pc code 73) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[75]
    (.letOp (n := 78) (.out (π.pc code 73) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 73) (ForAllInputs (DataRetPre (π.pc code 73))) (retEffect) (Reg.operands [.gpr 4] [])) #v[75]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 78), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80) (some ⟨77, by decide⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (movR32M32LowEffect (π.pc code 62) 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 62) (ForAllInputs (DataLoadPre (π.pc code 62) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 62) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 62) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 63) (testR32R32Effect (π.pc code 63) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (testR32R32Effect (π.pc code 63) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 274, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 23, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 60) (testR32R32Effect (π.pc code 60) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (testR32R32Effect (π.pc code 60) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 271, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 59) (ForAllInputs (DataRmwPre (π.pc code 59) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 59) + BitVec.ofNat 64 5)) 8)) (subMImm8Effect (π.pc code 59) 5 64 (.base 15 (.d8 0x8)) 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.terminate (.br ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (cmpMImm8Effect (π.pc code 57) 8 64 (.base 15 (.d32 0xc0)) 0x0) (EffectPart.reads (.flag .SF) [.gpr 15] []) (.flag .SF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 57) (ForAllInputs (DataLoadPre (π.pc code 57) (fun s => AddrMode.addr (.base 15 (.d32 0xc0)) s ((π.pc code 57) + BitVec.ofNat 64 8)) 8)) (cmpMImm8Effect (π.pc code 57) 8 64 (.base 15 (.d32 0xc0)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (cmpR32R32Effect (π.pc code 55) 2 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 0]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (cmpR32R32Effect (π.pc code 55) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 52, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (leaR64Effect (π.pc code 52) 6 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (leaR64Effect (π.pc code 52) 6 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 53) (ForAllInputs (DataStorePre (π.pc code 53) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 53) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 53) 6 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 6, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 58) (.out (π.pc code 54) (movzxR32M8Effect (π.pc code 54) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 54) (ForAllInputs (DataLoadPre (π.pc code 54) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 54) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 54) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (cmpR64R64Effect (π.pc code 50) 0 6) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 6] []) (.flag .ZF)) #v[0, 6]
    (.letOp (n := 56) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (cmpR64R64Effect (π.pc code 50) 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[0, 6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 50, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movzxR32M8Effect (π.pc code 45) 5 2 (.sib 12 none 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 45) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 45) 5 2 (.sib 12 none 0 .none)) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 46) (movR64M64Effect (π.pc code 46) 0 (.base 15 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 46) (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 46) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 46) 0 (.base 15 (.d8 0x8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 47) (movR64M64Effect (π.pc code 47) 6 (.base 15 (.d32 0xb8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 15] []) (.reg (.gpr 6))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.base 15 (.d32 0xb8)) s ((π.pc code 47) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 47) 6 (.base 15 (.d32 0xb8))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 48) (cmpR8Imm8Effect (π.pc code 48) 3 2 0x25) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (cmpR8Imm8Effect (π.pc code 48) 3 2 0x25) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 41, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 16, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (xorR32R32Effect (π.pc code 42) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (xorR32R32Effect (π.pc code 42) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 43) (movR64R64Effect (π.pc code 43) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (movR64R64Effect (π.pc code 43) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 44) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 45)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 44) (ForAllInputs (DataPushPre (π.pc code 44))) (callEffect (fun _ => (π.sym "__shlim")) (π.pc code 45)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 45⟩) #v[]
    (.terminate (.call ⟨.fn "__shlim", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 15, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movzxR32M8Effect (π.pc code 39) 6 0 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x1)) s ((π.pc code 39) + BitVec.ofNat 64 6)) 1)) (movzxR32M8Effect (π.pc code 39) 6 0 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 40) (cmpAlImm8Effect (π.pc code 40) 0x25) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (cmpAlImm8Effect (π.pc code 40) 0x25) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 53, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (cmpAlImm8Effect (π.pc code 37) 0x25) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (cmpAlImm8Effect (π.pc code 37) 0x25) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (cmpAlImm8Effect (π.pc code 35) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (cmpAlImm8Effect (π.pc code 35) 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movzxR32R8Effect (π.pc code 31) 3 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movzxR32R8Effect (π.pc code 31) 3 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 32) (subR32Imm8Effect (π.pc code 32) 3 2 0x9) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (subR32Imm8Effect (π.pc code 32) 3 2 0x9) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 33) (cmpR32Imm8Effect (π.pc code 33) 3 2 0x4) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 33) (cmpR32Imm8Effect (π.pc code 33) 3 2 0x4) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (cmpR32Imm8Effect (π.pc code 33) 3 2 0x4) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movzxR32M8Effect (π.pc code 28) 5 0 (.sib 12 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 28) (ForAllInputs (DataLoadPre (π.pc code 28) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 28) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 28) 5 0 (.sib 12 none 0 .none)) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 29) (testR8R8Effect (π.pc code 29) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (testR8R8Effect (π.pc code 29) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 22, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 10, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (xorR32R32Effect (π.pc code 26) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (xorR32R32Effect (π.pc code 26) 3 13 13) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 27) (xorR32R32Effect (π.pc code 27) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (xorR32R32Effect (π.pc code 27) 2 5 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 9, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (cmpMImm8Effect (π.pc code 23) 5 64 (.base 15 (.d8 0x8)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 23) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 23) 5 64 (.base 15 (.d8 0x8)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 24) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 24) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 58) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 58) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 23)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 22) (ForAllInputs (DataPushPre (π.pc code 22))) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 23)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 23⟩) #v[]
    (.terminate (.call ⟨.fn "__lockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b5 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 2, RegMap.args (entryMap (live 5)) 55⟩)

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (cmpMImm8Effect (π.pc code 18) 5 64 (.base 15 (.d8 0x8)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 15 (.d8 0x8)) s ((π.pc code 18) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 18) 5 64 (.base 15 (.d8 0x8)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 19) (movR32Imm32Effect (π.pc code 19) 5 5 0xffffffff) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32Imm32Effect (π.pc code 19) 5 5 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 23, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (callEffect (fun _ => (π.sym "__toread")) (π.pc code 18)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (callEffect (fun _ => (π.sym "__toread")) (π.pc code 18)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 18⟩) #v[]
    (.terminate (.call ⟨.fn "__toread", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 15) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 15) 8 (.sib 4 none 0 (.d8 0x8)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 8, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (cmpMImm8Effect (π.pc code 13) 5 64 (.base 7 (.d8 0x8)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 13) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 13) 5 64 (.base 7 (.d8 0x8)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 15 7) (EffectPart.reads (.reg (.gpr 15)) [.gpr 7] []) (.reg (.gpr 15))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 15 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 73) (.out (π.pc code 9) (subR64Imm32Effect (π.pc code 9) 4 0x168) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (subR64Imm32Effect (π.pc code 9) 4 0x168) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 75) (.out (π.pc code 10) (movR32M32LowEffect (π.pc code 10) 0 (.base 7 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 76) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 7 (.d32 0x8c)) s ((π.pc code 10) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 10) 0 (.base 7 (.d32 0x8c))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 77) (.out (π.pc code 11) (testR32R32Effect (π.pc code 11) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[75, 75]
    (.letOp (n := 78) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (testR32R32Effect (π.pc code 11) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[75, 75]
    (.letOp (n := 79) (.pure (condOp 9)) #v[77]
    (.terminate (.condBr (Fin.last 79) ⟨.local 6, RegMap.args [(0, 75), (1, 1), (2, 2), (3, 71), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 57), (20, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩ ⟨.local 1, RegMap.args [(0, 75), (1, 1), (2, 2), (3, 71), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 57), (20, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) (.node (b127 π) (.node (b255 π) .nil .nil) .nil) (.node (b191 π) .nil .nil)) (.node
    (b95 π) (.node (b159 π) (.node (b287 π) .nil .nil) .nil) (.node (b223 π) .nil .nil))) (.node
    (b47 π) (.node (b79 π) (.node (b143 π) (.node (b271 π) .nil .nil) .nil) (.node
    (b207 π) .nil .nil)) (.node (b111 π) (.node (b175 π) .nil .nil) (.node (b239 π) .nil .nil))))
    (.node (b23 π) (.node (b39 π) (.node (b71 π) (.node (b135 π) (.node (b263 π) .nil .nil) .nil)
    (.node (b199 π) .nil .nil)) (.node (b103 π) (.node (b167 π) .nil .nil) (.node
    (b231 π) .nil .nil))) (.node (b55 π) (.node (b87 π) (.node (b151 π) (.node
    (b279 π) .nil .nil) .nil) (.node (b215 π) .nil .nil)) (.node (b119 π) (.node
    (b183 π) .nil .nil) (.node (b247 π) .nil .nil))))) (.node (b11 π) (.node (b19 π) (.node
    (b35 π) (.node (b67 π) (.node (b131 π) (.node (b259 π) .nil .nil) .nil) (.node
    (b195 π) .nil .nil)) (.node (b99 π) (.node (b163 π) .nil .nil) (.node (b227 π) .nil .nil)))
    (.node (b51 π) (.node (b83 π) (.node (b147 π) (.node (b275 π) .nil .nil) .nil) (.node
    (b211 π) .nil .nil)) (.node (b115 π) (.node (b179 π) .nil .nil) (.node (b243 π) .nil .nil))))
    (.node (b27 π) (.node (b43 π) (.node (b75 π) (.node (b139 π) (.node (b267 π) .nil .nil) .nil)
    (.node (b203 π) .nil .nil)) (.node (b107 π) (.node (b171 π) .nil .nil) (.node
    (b235 π) .nil .nil))) (.node (b59 π) (.node (b91 π) (.node (b155 π) (.node
    (b283 π) .nil .nil) .nil) (.node (b219 π) .nil .nil)) (.node (b123 π) (.node
    (b187 π) .nil .nil) (.node (b251 π) .nil .nil)))))) (.node (b5 π) (.node (b9 π) (.node (b17 π)
    (.node (b33 π) (.node (b65 π) (.node (b129 π) (.node (b257 π) .nil .nil) .nil) (.node
    (b193 π) .nil .nil)) (.node (b97 π) (.node (b161 π) .nil .nil) (.node (b225 π) .nil .nil)))
    (.node (b49 π) (.node (b81 π) (.node (b145 π) (.node (b273 π) .nil .nil) .nil) (.node
    (b209 π) .nil .nil)) (.node (b113 π) (.node (b177 π) .nil .nil) (.node (b241 π) .nil .nil))))
    (.node (b25 π) (.node (b41 π) (.node (b73 π) (.node (b137 π) (.node (b265 π) .nil .nil) .nil)
    (.node (b201 π) .nil .nil)) (.node (b105 π) (.node (b169 π) .nil .nil) (.node
    (b233 π) .nil .nil))) (.node (b57 π) (.node (b89 π) (.node (b153 π) (.node
    (b281 π) .nil .nil) .nil) (.node (b217 π) .nil .nil)) (.node (b121 π) (.node
    (b185 π) .nil .nil) (.node (b249 π) .nil .nil))))) (.node (b13 π) (.node (b21 π) (.node
    (b37 π) (.node (b69 π) (.node (b133 π) (.node (b261 π) .nil .nil) .nil) (.node
    (b197 π) .nil .nil)) (.node (b101 π) (.node (b165 π) .nil .nil) (.node (b229 π) .nil .nil)))
    (.node (b53 π) (.node (b85 π) (.node (b149 π) (.node (b277 π) .nil .nil) .nil) (.node
    (b213 π) .nil .nil)) (.node (b117 π) (.node (b181 π) .nil .nil) (.node (b245 π) .nil .nil))))
    (.node (b29 π) (.node (b45 π) (.node (b77 π) (.node (b141 π) (.node (b269 π) .nil .nil) .nil)
    (.node (b205 π) .nil .nil)) (.node (b109 π) (.node (b173 π) .nil .nil) (.node
    (b237 π) .nil .nil))) (.node (b61 π) (.node (b93 π) (.node (b157 π) (.node
    (b285 π) .nil .nil) .nil) (.node (b221 π) .nil .nil)) (.node (b125 π) (.node
    (b189 π) .nil .nil) (.node (b253 π) .nil .nil))))))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) (.node (b32 π) (.node (b64 π) (.node (b128 π) (.node (b256 π) .nil .nil) .nil)
    (.node (b192 π) .nil .nil)) (.node (b96 π) (.node (b160 π) .nil .nil) (.node
    (b224 π) .nil .nil))) (.node (b48 π) (.node (b80 π) (.node (b144 π) (.node
    (b272 π) .nil .nil) .nil) (.node (b208 π) .nil .nil)) (.node (b112 π) (.node
    (b176 π) .nil .nil) (.node (b240 π) .nil .nil)))) (.node (b24 π) (.node (b40 π) (.node (b72 π)
    (.node (b136 π) (.node (b264 π) .nil .nil) .nil) (.node (b200 π) .nil .nil)) (.node (b104 π)
    (.node (b168 π) .nil .nil) (.node (b232 π) .nil .nil))) (.node (b56 π) (.node (b88 π) (.node
    (b152 π) (.node (b280 π) .nil .nil) .nil) (.node (b216 π) .nil .nil)) (.node (b120 π) (.node
    (b184 π) .nil .nil) (.node (b248 π) .nil .nil))))) (.node (b12 π) (.node (b20 π) (.node
    (b36 π) (.node (b68 π) (.node (b132 π) (.node (b260 π) .nil .nil) .nil) (.node
    (b196 π) .nil .nil)) (.node (b100 π) (.node (b164 π) .nil .nil) (.node (b228 π) .nil .nil)))
    (.node (b52 π) (.node (b84 π) (.node (b148 π) (.node (b276 π) .nil .nil) .nil) (.node
    (b212 π) .nil .nil)) (.node (b116 π) (.node (b180 π) .nil .nil) (.node (b244 π) .nil .nil))))
    (.node (b28 π) (.node (b44 π) (.node (b76 π) (.node (b140 π) (.node (b268 π) .nil .nil) .nil)
    (.node (b204 π) .nil .nil)) (.node (b108 π) (.node (b172 π) .nil .nil) (.node
    (b236 π) .nil .nil))) (.node (b60 π) (.node (b92 π) (.node (b156 π) (.node
    (b284 π) .nil .nil) .nil) (.node (b220 π) .nil .nil)) (.node (b124 π) (.node
    (b188 π) .nil .nil) (.node (b252 π) .nil .nil)))))) (.node (b6 π) (.node (b10 π) (.node
    (b18 π) (.node (b34 π) (.node (b66 π) (.node (b130 π) (.node (b258 π) .nil .nil) .nil) (.node
    (b194 π) .nil .nil)) (.node (b98 π) (.node (b162 π) .nil .nil) (.node (b226 π) .nil .nil)))
    (.node (b50 π) (.node (b82 π) (.node (b146 π) (.node (b274 π) .nil .nil) .nil) (.node
    (b210 π) .nil .nil)) (.node (b114 π) (.node (b178 π) .nil .nil) (.node (b242 π) .nil .nil))))
    (.node (b26 π) (.node (b42 π) (.node (b74 π) (.node (b138 π) (.node (b266 π) .nil .nil) .nil)
    (.node (b202 π) .nil .nil)) (.node (b106 π) (.node (b170 π) .nil .nil) (.node
    (b234 π) .nil .nil))) (.node (b58 π) (.node (b90 π) (.node (b154 π) (.node
    (b282 π) .nil .nil) .nil) (.node (b218 π) .nil .nil)) (.node (b122 π) (.node
    (b186 π) .nil .nil) (.node (b250 π) .nil .nil))))) (.node (b14 π) (.node (b22 π) (.node
    (b38 π) (.node (b70 π) (.node (b134 π) (.node (b262 π) .nil .nil) .nil) (.node
    (b198 π) .nil .nil)) (.node (b102 π) (.node (b166 π) .nil .nil) (.node (b230 π) .nil .nil)))
    (.node (b54 π) (.node (b86 π) (.node (b150 π) (.node (b278 π) .nil .nil) .nil) (.node
    (b214 π) .nil .nil)) (.node (b118 π) (.node (b182 π) .nil .nil) (.node (b246 π) .nil .nil))))
    (.node (b30 π) (.node (b46 π) (.node (b78 π) (.node (b142 π) (.node (b270 π) .nil .nil) .nil)
    (.node (b206 π) .nil .nil)) (.node (b110 π) (.node (b174 π) .nil .nil) (.node
    (b238 π) .nil .nil))) (.node (b62 π) (.node (b94 π) (.node (b158 π) (.node
    (b286 π) .nil .nil) .nil) (.node (b222 π) .nil .nil)) (.node (b126 π) (.node
    (b190 π) .nil .nil) (.node (b254 π) .nil .nil))))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"vfscanf", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40f340 : Nat := 0
noncomputable abbrev block_0x40f364 : Nat := 1
noncomputable abbrev block_0x40f36b : Nat := 2
noncomputable abbrev block_0x40f375 : Nat := 3
noncomputable abbrev block_0x40f37a : Nat := 4
noncomputable abbrev block_0x40f38a : Nat := 5
noncomputable abbrev block_0x40f38c : Nat := 6
noncomputable abbrev block_0x40f391 : Nat := 7
noncomputable abbrev block_0x40f3a0 : Nat := 8
noncomputable abbrev block_0x40f3a5 : Nat := 9
noncomputable abbrev block_0x40f3ae : Nat := 10
noncomputable abbrev block_0x40f3bd : Nat := 11
noncomputable abbrev block_0x40f3c5 : Nat := 12
noncomputable abbrev block_0x40f3c9 : Nat := 13
noncomputable abbrev block_0x40f3d7 : Nat := 14
noncomputable abbrev block_0x40f3e1 : Nat := 15
noncomputable abbrev block_0x40f3fa : Nat := 16
noncomputable abbrev block_0x40f403 : Nat := 17
noncomputable abbrev block_0x40f40e : Nat := 18
noncomputable abbrev block_0x40f416 : Nat := 19
noncomputable abbrev block_0x40f420 : Nat := 20
noncomputable abbrev block_0x40f425 : Nat := 21
noncomputable abbrev block_0x40f42d : Nat := 22
noncomputable abbrev block_0x40f439 : Nat := 23
noncomputable abbrev block_0x40f44d : Nat := 24
noncomputable abbrev block_0x40f45a : Nat := 25
noncomputable abbrev block_0x40f461 : Nat := 26
noncomputable abbrev block_0x40f480 : Nat := 27
noncomputable abbrev block_0x40f498 : Nat := 28
noncomputable abbrev block_0x40f49d : Nat := 29
noncomputable abbrev block_0x40f4a7 : Nat := 30
noncomputable abbrev block_0x40f4c0 : Nat := 31
noncomputable abbrev block_0x40f4cd : Nat := 32
noncomputable abbrev block_0x40f4d8 : Nat := 33
noncomputable abbrev block_0x40f4e0 : Nat := 34
noncomputable abbrev block_0x40f4e5 : Nat := 35
noncomputable abbrev block_0x40f4f3 : Nat := 36
noncomputable abbrev block_0x40f4fb : Nat := 37
noncomputable abbrev block_0x40f509 : Nat := 38
noncomputable abbrev block_0x40f512 : Nat := 39
noncomputable abbrev block_0x40f51a : Nat := 40
noncomputable abbrev block_0x40f51c : Nat := 41
noncomputable abbrev block_0x40f523 : Nat := 42
noncomputable abbrev block_0x40f52b : Nat := 43
noncomputable abbrev block_0x40f540 : Nat := 44
noncomputable abbrev block_0x40f544 : Nat := 45
noncomputable abbrev block_0x40f54d : Nat := 46
noncomputable abbrev block_0x40f558 : Nat := 47
noncomputable abbrev block_0x40f560 : Nat := 48
noncomputable abbrev block_0x40f565 : Nat := 49
noncomputable abbrev block_0x40f573 : Nat := 50
noncomputable abbrev block_0x40f57b : Nat := 51
noncomputable abbrev block_0x40f585 : Nat := 52
noncomputable abbrev block_0x40f59f : Nat := 53
noncomputable abbrev block_0x40f5a3 : Nat := 54
noncomputable abbrev block_0x40f5ae : Nat := 55
noncomputable abbrev block_0x40f5b6 : Nat := 56
noncomputable abbrev block_0x40f5bd : Nat := 57
noncomputable abbrev block_0x40f5c8 : Nat := 58
noncomputable abbrev block_0x40f5d4 : Nat := 59
noncomputable abbrev block_0x40f5d9 : Nat := 60
noncomputable abbrev block_0x40f5f0 : Nat := 61
noncomputable abbrev block_0x40f5fa : Nat := 62
noncomputable abbrev block_0x40f60d : Nat := 63
noncomputable abbrev block_0x40f620 : Nat := 64
noncomputable abbrev block_0x40f632 : Nat := 65
noncomputable abbrev block_0x40f63e : Nat := 66
noncomputable abbrev block_0x40f64a : Nat := 67
noncomputable abbrev block_0x40f655 : Nat := 68
noncomputable abbrev block_0x40f65d : Nat := 69
noncomputable abbrev block_0x40f674 : Nat := 70
noncomputable abbrev block_0x40f67c : Nat := 71
noncomputable abbrev block_0x40f684 : Nat := 72
noncomputable abbrev block_0x40f690 : Nat := 73
noncomputable abbrev block_0x40f692 : Nat := 74
noncomputable abbrev block_0x40f69e : Nat := 75
noncomputable abbrev block_0x40f6a8 : Nat := 76
noncomputable abbrev block_0x40f6b2 : Nat := 77
noncomputable abbrev block_0x40f6b7 : Nat := 78
noncomputable abbrev block_0x40f6e7 : Nat := 79
noncomputable abbrev block_0x40f6eb : Nat := 80
noncomputable abbrev block_0x40f6fc : Nat := 81
noncomputable abbrev block_0x40f6fe : Nat := 82
noncomputable abbrev block_0x40f706 : Nat := 83
noncomputable abbrev block_0x40f708 : Nat := 84
noncomputable abbrev block_0x40f710 : Nat := 85
noncomputable abbrev block_0x40f728 : Nat := 86
noncomputable abbrev block_0x40f737 : Nat := 87
noncomputable abbrev block_0x40f747 : Nat := 88
noncomputable abbrev block_0x40f755 : Nat := 89
noncomputable abbrev block_0x40f75d : Nat := 90
noncomputable abbrev block_0x40f76e : Nat := 91
noncomputable abbrev block_0x40f77a : Nat := 92
noncomputable abbrev block_0x40f780 : Nat := 93
noncomputable abbrev block_0x40f78c : Nat := 94
noncomputable abbrev block_0x40f79f : Nat := 95
noncomputable abbrev block_0x40f7a4 : Nat := 96
noncomputable abbrev block_0x40f7ad : Nat := 97
noncomputable abbrev block_0x40f7b7 : Nat := 98
noncomputable abbrev block_0x40f7c3 : Nat := 99
noncomputable abbrev block_0x40f7d1 : Nat := 100
noncomputable abbrev block_0x40f7e0 : Nat := 101
noncomputable abbrev block_0x40f7eb : Nat := 102
noncomputable abbrev block_0x40f7f6 : Nat := 103
noncomputable abbrev block_0x40f809 : Nat := 104
noncomputable abbrev block_0x40f81a : Nat := 105
noncomputable abbrev block_0x40f822 : Nat := 106
noncomputable abbrev block_0x40f82c : Nat := 107
noncomputable abbrev block_0x40f831 : Nat := 108
noncomputable abbrev block_0x40f841 : Nat := 109
noncomputable abbrev block_0x40f851 : Nat := 110
noncomputable abbrev block_0x40f862 : Nat := 111
noncomputable abbrev block_0x40f876 : Nat := 112
noncomputable abbrev block_0x40f88b : Nat := 113
noncomputable abbrev block_0x40f8a0 : Nat := 114
noncomputable abbrev block_0x40f8a3 : Nat := 115
noncomputable abbrev block_0x40f8ae : Nat := 116
noncomputable abbrev block_0x40f8b6 : Nat := 117
noncomputable abbrev block_0x40f8c5 : Nat := 118
noncomputable abbrev block_0x40f8cf : Nat := 119
noncomputable abbrev block_0x40f8e0 : Nat := 120
noncomputable abbrev block_0x40f8f1 : Nat := 121
noncomputable abbrev block_0x40f8fc : Nat := 122
noncomputable abbrev block_0x40f904 : Nat := 123
noncomputable abbrev block_0x40f909 : Nat := 124
noncomputable abbrev block_0x40f917 : Nat := 125
noncomputable abbrev block_0x40f91f : Nat := 126
noncomputable abbrev block_0x40f932 : Nat := 127
noncomputable abbrev block_0x40f940 : Nat := 128
noncomputable abbrev block_0x40f94c : Nat := 129
noncomputable abbrev block_0x40f959 : Nat := 130
noncomputable abbrev block_0x40f966 : Nat := 131
noncomputable abbrev block_0x40f96e : Nat := 132
noncomputable abbrev block_0x40f987 : Nat := 133
noncomputable abbrev block_0x40f992 : Nat := 134
noncomputable abbrev block_0x40f99e : Nat := 135
noncomputable abbrev block_0x40f9a9 : Nat := 136
noncomputable abbrev block_0x40f9b9 : Nat := 137
noncomputable abbrev block_0x40f9c9 : Nat := 138
noncomputable abbrev block_0x40f9d5 : Nat := 139
noncomputable abbrev block_0x40f9e2 : Nat := 140
noncomputable abbrev block_0x40f9ea : Nat := 141
noncomputable abbrev block_0x40f9ef : Nat := 142
noncomputable abbrev block_0x40f9f7 : Nat := 143
noncomputable abbrev block_0x40f9ff : Nat := 144
noncomputable abbrev block_0x40fa04 : Nat := 145
noncomputable abbrev block_0x40fa10 : Nat := 146
noncomputable abbrev block_0x40fa24 : Nat := 147
noncomputable abbrev block_0x40fa30 : Nat := 148
noncomputable abbrev block_0x40fa3a : Nat := 149
noncomputable abbrev block_0x40fa45 : Nat := 150
noncomputable abbrev block_0x40fa53 : Nat := 151
noncomputable abbrev block_0x40fa61 : Nat := 152
noncomputable abbrev block_0x40fa66 : Nat := 153
noncomputable abbrev block_0x40fa83 : Nat := 154
noncomputable abbrev block_0x40fa8a : Nat := 155
noncomputable abbrev block_0x40fa90 : Nat := 156
noncomputable abbrev block_0x40faa3 : Nat := 157
noncomputable abbrev block_0x40fab5 : Nat := 158
noncomputable abbrev block_0x40faba : Nat := 159
noncomputable abbrev block_0x40fac2 : Nat := 160
noncomputable abbrev block_0x40facd : Nat := 161
noncomputable abbrev block_0x40fae1 : Nat := 162
noncomputable abbrev block_0x40faf8 : Nat := 163
noncomputable abbrev block_0x40fafc : Nat := 164
noncomputable abbrev block_0x40fb01 : Nat := 165
noncomputable abbrev block_0x40fb0f : Nat := 166
noncomputable abbrev block_0x40fb21 : Nat := 167
noncomputable abbrev block_0x40fb30 : Nat := 168
noncomputable abbrev block_0x40fb34 : Nat := 169
noncomputable abbrev block_0x40fb3e : Nat := 170
noncomputable abbrev block_0x40fb47 : Nat := 171
noncomputable abbrev block_0x40fb55 : Nat := 172
noncomputable abbrev block_0x40fb5a : Nat := 173
noncomputable abbrev block_0x40fb62 : Nat := 174
noncomputable abbrev block_0x40fb6c : Nat := 175
noncomputable abbrev block_0x40fb73 : Nat := 176
noncomputable abbrev block_0x40fb81 : Nat := 177
noncomputable abbrev block_0x40fb98 : Nat := 178
noncomputable abbrev block_0x40fbb3 : Nat := 179
noncomputable abbrev block_0x40fbc4 : Nat := 180
noncomputable abbrev block_0x40fbcf : Nat := 181
noncomputable abbrev block_0x40fbdf : Nat := 182
noncomputable abbrev block_0x40fbff : Nat := 183
noncomputable abbrev block_0x40fc0a : Nat := 184
noncomputable abbrev block_0x40fc14 : Nat := 185
noncomputable abbrev block_0x40fc1e : Nat := 186
noncomputable abbrev block_0x40fc2a : Nat := 187
noncomputable abbrev block_0x40fc38 : Nat := 188
noncomputable abbrev block_0x40fc46 : Nat := 189
noncomputable abbrev block_0x40fc67 : Nat := 190
noncomputable abbrev block_0x40fc6c : Nat := 191
noncomputable abbrev block_0x40fc7b : Nat := 192
noncomputable abbrev block_0x40fc8d : Nat := 193
noncomputable abbrev block_0x40fc9b : Nat := 194
noncomputable abbrev block_0x40fca2 : Nat := 195
noncomputable abbrev block_0x40fcaa : Nat := 196
noncomputable abbrev block_0x40fcb6 : Nat := 197
noncomputable abbrev block_0x40fcc3 : Nat := 198
noncomputable abbrev block_0x40fccf : Nat := 199
noncomputable abbrev block_0x40fcdc : Nat := 200
noncomputable abbrev block_0x40fce4 : Nat := 201
noncomputable abbrev block_0x40fcf6 : Nat := 202
noncomputable abbrev block_0x40fd00 : Nat := 203
noncomputable abbrev block_0x40fd0a : Nat := 204
noncomputable abbrev block_0x40fd0f : Nat := 205
noncomputable abbrev block_0x40fd12 : Nat := 206
noncomputable abbrev block_0x40fd1f : Nat := 207
noncomputable abbrev block_0x40fd2a : Nat := 208
noncomputable abbrev block_0x40fd3b : Nat := 209
noncomputable abbrev block_0x40fd4f : Nat := 210
noncomputable abbrev block_0x40fd6e : Nat := 211
noncomputable abbrev block_0x40fd7c : Nat := 212
noncomputable abbrev block_0x40fd88 : Nat := 213
noncomputable abbrev block_0x40fd95 : Nat := 214
noncomputable abbrev block_0x40fd9c : Nat := 215
noncomputable abbrev block_0x40fda9 : Nat := 216
noncomputable abbrev block_0x40fdae : Nat := 217
noncomputable abbrev block_0x40fdbb : Nat := 218
noncomputable abbrev block_0x40fdc8 : Nat := 219
noncomputable abbrev block_0x40fdd5 : Nat := 220
noncomputable abbrev block_0x40fde2 : Nat := 221
noncomputable abbrev block_0x40fdeb : Nat := 222
noncomputable abbrev block_0x40fdf4 : Nat := 223
noncomputable abbrev block_0x40fe02 : Nat := 224
noncomputable abbrev block_0x40fe0a : Nat := 225
noncomputable abbrev block_0x40fe1b : Nat := 226
noncomputable abbrev block_0x40fe26 : Nat := 227
noncomputable abbrev block_0x40fe2e : Nat := 228
noncomputable abbrev block_0x40fe3d : Nat := 229
noncomputable abbrev block_0x40fe45 : Nat := 230
noncomputable abbrev block_0x40fe4f : Nat := 231
noncomputable abbrev block_0x40fe57 : Nat := 232
noncomputable abbrev block_0x40fe63 : Nat := 233
noncomputable abbrev block_0x40fe81 : Nat := 234
noncomputable abbrev block_0x40fe89 : Nat := 235
noncomputable abbrev block_0x40fe95 : Nat := 236
noncomputable abbrev block_0x40fea2 : Nat := 237
noncomputable abbrev block_0x40feaf : Nat := 238
noncomputable abbrev block_0x40fec9 : Nat := 239
noncomputable abbrev block_0x40fed4 : Nat := 240
noncomputable abbrev block_0x40fee0 : Nat := 241
noncomputable abbrev block_0x40feeb : Nat := 242
noncomputable abbrev block_0x40ff0a : Nat := 243
noncomputable abbrev block_0x40ff26 : Nat := 244
noncomputable abbrev block_0x40ff33 : Nat := 245
noncomputable abbrev block_0x40ff49 : Nat := 246
noncomputable abbrev block_0x40ff61 : Nat := 247
noncomputable abbrev block_0x40ff6c : Nat := 248
noncomputable abbrev block_0x40ff79 : Nat := 249
noncomputable abbrev block_0x40ff8e : Nat := 250
noncomputable abbrev block_0x40ff96 : Nat := 251
noncomputable abbrev block_0x40ffb0 : Nat := 252
noncomputable abbrev block_0x40ffcb : Nat := 253
noncomputable abbrev block_0x40ffe5 : Nat := 254
noncomputable abbrev block_0x410000 : Nat := 255
noncomputable abbrev block_0x41000e : Nat := 256
noncomputable abbrev block_0x410023 : Nat := 257
noncomputable abbrev block_0x41002a : Nat := 258
noncomputable abbrev block_0x410033 : Nat := 259
noncomputable abbrev block_0x410038 : Nat := 260
noncomputable abbrev block_0x41003c : Nat := 261
noncomputable abbrev block_0x41003e : Nat := 262
noncomputable abbrev block_0x410046 : Nat := 263
noncomputable abbrev block_0x410063 : Nat := 264
noncomputable abbrev block_0x41007a : Nat := 265
noncomputable abbrev block_0x410097 : Nat := 266
noncomputable abbrev block_0x410099 : Nat := 267
noncomputable abbrev block_0x4100a1 : Nat := 268
noncomputable abbrev block_0x4100b0 : Nat := 269
noncomputable abbrev block_0x4100be : Nat := 270
noncomputable abbrev block_0x4100c3 : Nat := 271
noncomputable abbrev block_0x4100d2 : Nat := 272
noncomputable abbrev block_0x4100e0 : Nat := 273
noncomputable abbrev block_0x4100e8 : Nat := 274
noncomputable abbrev block_0x4100f0 : Nat := 275
noncomputable abbrev block_0x4100f5 : Nat := 276
noncomputable abbrev block_0x4100fc : Nat := 277
noncomputable abbrev block_0x410101 : Nat := 278
noncomputable abbrev block_0x410112 : Nat := 279
noncomputable abbrev block_0x41012a : Nat := 280
noncomputable abbrev block_0x410135 : Nat := 281
noncomputable abbrev block_0x410145 : Nat := 282
noncomputable abbrev block_0x410155 : Nat := 283
noncomputable abbrev block_0x41015d : Nat := 284
noncomputable abbrev block_0x410165 : Nat := 285
noncomputable abbrev block_0x410178 : Nat := 286
noncomputable abbrev block_0x410190 : Nat := 287

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 288 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 288 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.vfscanf
