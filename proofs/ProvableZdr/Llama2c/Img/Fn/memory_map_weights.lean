/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.memory_map_weights

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x49, 0x89, 0xFC, 0x48, 0x89, 0xD7, 0x55, 0x53,
    0x48, 0x83, 0xEC, 0x58, 0x8B, 0x06, 0x48, 0x89, 0x74, 0x24, 0x18, 0x89, 0x4C, 0x24, 0x2C, 0x48,
    0x89, 0xF1, 0x8B, 0x76, 0x0C, 0x99, 0x89, 0x04, 0x24, 0x44, 0x8B, 0x79, 0x08, 0xF7, 0xFE, 0x89,
    0x74, 0x24, 0x38, 0x8B, 0x34, 0x24, 0x49, 0x89, 0x7C, 0x24, 0x10, 0x89, 0x44, 0x24, 0x10, 0x89,
    0xF0, 0x41, 0x0F, 0xAF, 0xC7, 0x48, 0x98, 0x48, 0xC1, 0xE0, 0x02, 0x48, 0x01, 0xC7, 0x49, 0x89,
    0x7C, 0x24, 0x18, 0x48, 0x01, 0xC7, 0x48, 0x63, 0xC6, 0x0F, 0xAF, 0x71, 0x14, 0x49, 0x89, 0x7C,
    0x24, 0x58, 0x48, 0x8D, 0x1C, 0x87, 0xBF, 0x10, 0x00, 0x00, 0x00, 0x41, 0x89, 0xF6, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x4D, 0x63, 0xEE, 0x8B, 0x2D, 0x00, 0x00, 0x00, 0x00, 0x44, 0x89, 0x74, 0x24,
    0x08, 0x48, 0x89, 0xC6, 0x48, 0x89, 0x18, 0x4E, 0x8D, 0x04, 0x2B, 0x4A, 0x8D, 0x3C, 0xAD, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x89, 0x44, 0x24, 0x20, 0x4C, 0x89, 0xE8, 0x99, 0x4C, 0x89, 0x46, 0x08,
    0xF7, 0xFD, 0x49, 0x89, 0x34, 0x24, 0x4C, 0x89, 0x44, 0x24, 0x30, 0x48, 0x98, 0x4D, 0x8D, 0x34,
    0x80, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x54, 0x24, 0x08, 0x31, 0xC9, 0x4C, 0x8B, 0x44, 0x24,
    0x30, 0x49, 0x89, 0x44, 0x24, 0x08, 0x8B, 0x74, 0x24, 0x38, 0x48, 0x89, 0xC7, 0x85, 0xD2, 0x7E,
    0x36, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x40, 0x00,
    0x89, 0xC8, 0x66, 0x0F, 0xEF, 0xC0, 0x99, 0xF7, 0xFD, 0x0F, 0xBE, 0x14, 0x0B, 0xF3, 0x0F, 0x2A,
    0xC2, 0x48, 0x98, 0xF3, 0x41, 0x0F, 0x59, 0x04, 0x80, 0xF3, 0x0F, 0x11, 0x04, 0x8F, 0x48, 0x83,
    0xC1, 0x01, 0x49, 0x39, 0xCD, 0x75, 0xD9, 0x8B, 0x44, 0x24, 0x10, 0x49, 0x63, 0xDF, 0x48, 0xC1,
    0xE3, 0x04, 0x0F, 0xAF, 0xF0, 0x8B, 0x04, 0x24, 0x48, 0x89, 0xDF, 0x0F, 0xAF, 0xF0, 0x89, 0x74,
    0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x45, 0x85, 0xFF, 0x48, 0x63, 0x74, 0x24, 0x08, 0x48,
    0x89, 0xC7, 0x0F, 0x8E, 0x30, 0x03, 0x00, 0x00, 0x89, 0xF0, 0x4C, 0x8D, 0x14, 0x3B, 0x4C, 0x89,
    0xF1, 0x99, 0xF7, 0xFD, 0x48, 0x89, 0xFA, 0x48, 0x98, 0x4C, 0x8D, 0x04, 0x86, 0x66, 0x66, 0x2E,
    0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8D, 0x04, 0x0E, 0x48, 0x89, 0x0A, 0x48, 0x83, 0xC2, 0x10, 0x4C, 0x01, 0xC1, 0x48, 0x89,
    0x42, 0xF8, 0x4C, 0x39, 0xD2, 0x75, 0xE9, 0x41, 0x8D, 0x47, 0xFF, 0x4D, 0x01, 0xC6, 0x44, 0x8B,
    0x7C, 0x24, 0x10, 0x49, 0x89, 0x7C, 0x24, 0x20, 0x48, 0x89, 0x44, 0x24, 0x08, 0x49, 0x0F, 0xAF,
    0xC0, 0x48, 0x89, 0xDF, 0x48, 0x89, 0x74, 0x24, 0x40, 0x4C, 0x89, 0x44, 0x24, 0x38, 0x48, 0x89,
    0x44, 0x24, 0x30, 0x49, 0x01, 0xC6, 0x48, 0x8B, 0x44, 0x24, 0x18, 0x44, 0x0F, 0xAF, 0x78, 0x10,
    0x8B, 0x04, 0x24, 0x44, 0x0F, 0xAF, 0xF8, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x74, 0x24,
    0x40, 0x4C, 0x8B, 0x44, 0x24, 0x38, 0x4C, 0x89, 0xF7, 0x48, 0x89, 0xC1, 0x44, 0x89, 0xF8, 0x4D,
    0x63, 0xFF, 0x4C, 0x8D, 0x14, 0x0B, 0x99, 0xF7, 0xFD, 0x48, 0x89, 0xCA, 0x48, 0x98, 0x4D, 0x8D,
    0x0C, 0x87, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E,
    0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x49, 0x8D, 0x04, 0x3F, 0x48, 0x89, 0x3A, 0x48, 0x83, 0xC2, 0x10, 0x4C, 0x01, 0xCF, 0x48, 0x89,
    0x42, 0xF8, 0x4C, 0x39, 0xD2, 0x75, 0xE9, 0x4C, 0x8B, 0x54, 0x24, 0x08, 0x49, 0x89, 0x4C, 0x24,
    0x28, 0x4D, 0x01, 0xCE, 0x48, 0x89, 0xDF, 0x48, 0x89, 0x74, 0x24, 0x48, 0x4D, 0x0F, 0xAF, 0xD1,
    0x4C, 0x89, 0x44, 0x24, 0x40, 0x4C, 0x89, 0x4C, 0x24, 0x38, 0x4D, 0x01, 0xD6, 0x4C, 0x89, 0x54,
    0x24, 0x10, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x54, 0x24, 0x10, 0x48, 0x8B, 0x74, 0x24,
    0x48, 0x4C, 0x89, 0xF1, 0x4C, 0x8B, 0x4C, 0x24, 0x38, 0x4C, 0x8B, 0x44, 0x24, 0x40, 0x49, 0x89,
    0xC3, 0x48, 0x89, 0xC2, 0x48, 0x8D, 0x3C, 0x03, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x90,
    0x49, 0x8D, 0x04, 0x0F, 0x48, 0x89, 0x0A, 0x48, 0x83, 0xC2, 0x10, 0x4C, 0x01, 0xC9, 0x48, 0x89,
    0x42, 0xF8, 0x48, 0x39, 0xFA, 0x75, 0xE9, 0x4D, 0x89, 0x5C, 0x24, 0x30, 0x4D, 0x01, 0xCE, 0x48,
    0x89, 0xDF, 0x48, 0x89, 0x74, 0x24, 0x38, 0x4D, 0x01, 0xD6, 0x4C, 0x89, 0x44, 0x24, 0x10, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x74, 0x24, 0x38, 0x4C, 0x8B, 0x44, 0x24, 0x10, 0x4C, 0x89,
    0xF2, 0x49, 0x89, 0xC1, 0x48, 0x8D, 0x3C, 0x03, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x90,
    0x48, 0x8D, 0x0C, 0x16, 0x48, 0x89, 0x10, 0x48, 0x83, 0xC0, 0x10, 0x4C, 0x01, 0xC2, 0x48, 0x89,
    0x48, 0xF8, 0x48, 0x39, 0xF8, 0x75, 0xE9, 0x48, 0x8B, 0x44, 0x24, 0x18, 0x48, 0x8B, 0x74, 0x24,
    0x30, 0x4D, 0x01, 0xC6, 0x48, 0x89, 0xDF, 0x4D, 0x89, 0x4C, 0x24, 0x38, 0x44, 0x8B, 0x3C, 0x24,
    0x44, 0x0F, 0xAF, 0x78, 0x04, 0x4C, 0x01, 0xF6, 0x48, 0x89, 0x74, 0x24, 0x10, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x8B, 0x74, 0x24, 0x10, 0x48, 0x89, 0xC7, 0x44, 0x89, 0xF8, 0x4D, 0x63, 0xFF,
    0x99, 0x4C, 0x8D, 0x04, 0x1F, 0x48, 0x89, 0xF1, 0xF7, 0xFD, 0x48, 0x89, 0xFA, 0x48, 0x98, 0x4D,
    0x8D, 0x34, 0x87, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66,
    0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0x4A, 0x8D, 0x04, 0x39, 0x48, 0x89, 0x0A, 0x48, 0x83, 0xC2, 0x10, 0x4C, 0x01, 0xF1, 0x48, 0x89,
    0x42, 0xF8, 0x4C, 0x39, 0xC2, 0x75, 0xE9, 0x48, 0x8B, 0x6C, 0x24, 0x08, 0x49, 0x89, 0x7C, 0x24,
    0x40, 0x4C, 0x01, 0xF6, 0x48, 0x89, 0xDF, 0x49, 0x0F, 0xAF, 0xEE, 0x48, 0x01, 0xEE, 0x48, 0x89,
    0x34, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x34, 0x24, 0x49, 0x89, 0xC1, 0x48, 0x89,
    0xC2, 0x48, 0x8D, 0x3C, 0x18, 0x48, 0x89, 0xF1, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x90,
    0x4A, 0x8D, 0x04, 0x39, 0x48, 0x89, 0x0A, 0x48, 0x83, 0xC2, 0x10, 0x4C, 0x01, 0xF1, 0x48, 0x89,
    0x42, 0xF8, 0x48, 0x39, 0xD7, 0x75, 0xE9, 0x4D, 0x89, 0x4C, 0x24, 0x48, 0x4C, 0x01, 0xF6, 0x48,
    0x89, 0xDF, 0x4C, 0x8D, 0x04, 0x2E, 0x4C, 0x89, 0x04, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C,
    0x8B, 0x04, 0x24, 0x48, 0x89, 0xC2, 0x48, 0x01, 0xC3, 0x4C, 0x89, 0xC1, 0x0F, 0x1F, 0x40, 0x00]

noncomputable def bytes1 : List UInt8 :=
  [0x4A, 0x8D, 0x34, 0x39, 0x48, 0x89, 0x0A, 0x48, 0x83, 0xC2, 0x10, 0x4C, 0x01, 0xF1, 0x48, 0x89,
    0x72, 0xF8, 0x48, 0x39, 0xD3, 0x75, 0xE9, 0x4D, 0x01, 0xC6, 0x49, 0x01, 0xEE, 0x80, 0x7C, 0x24,
    0x2C, 0x00, 0x49, 0x89, 0x44, 0x24, 0x50, 0x74, 0x1F, 0x48, 0x8B, 0x44, 0x24, 0x20, 0x49, 0x89,
    0x44, 0x24, 0x60, 0x48, 0x83, 0xC4, 0x58, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41,
    0x5F, 0xC3, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0xBF, 0x10, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x4C, 0x89, 0x30, 0x4D, 0x01, 0xEE, 0x48, 0x89, 0x44, 0x24, 0x20, 0x4C, 0x89, 0x70,
    0x08, 0xEB, 0xC6, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0x49, 0x89, 0x44, 0x24, 0x20, 0x48, 0x89, 0xDF,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0x49, 0x89, 0x44, 0x24, 0x28, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x89, 0xDF, 0x49, 0x89, 0x44, 0x24, 0x30, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x89, 0xDF, 0x49, 0x89, 0x44, 0x24, 0x38, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0x49,
    0x89, 0x44, 0x24, 0x40, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0x49, 0x89, 0x44, 0x24,
    0x48, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x62, 0xFF, 0xFF, 0xFF]

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1].flatten
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 2), (0x8, 3), (0xb, 3), (0xe, 1), (0xf, 1),
    (0x10, 4), (0x14, 2), (0x16, 5), (0x1b, 4), (0x1f, 3), (0x22, 3), (0x25, 1), (0x26, 3),
    (0x29, 4), (0x2d, 2), (0x2f, 4), (0x33, 3), (0x36, 5), (0x3b, 4), (0x3f, 2), (0x41, 4),
    (0x45, 2), (0x47, 4), (0x4b, 3), (0x4e, 5), (0x53, 3), (0x56, 3), (0x59, 4), (0x5d, 5),
    (0x62, 4), (0x66, 5), (0x6b, 3), (0x6e, 5), (0x73, 3), (0x76, 6), (0x7c, 5), (0x81, 3),
    (0x84, 3), (0x87, 4), (0x8b, 8), (0x93, 5), (0x98, 3), (0x9b, 1), (0x9c, 4), (0xa0, 2),
    (0xa2, 4), (0xa6, 5), (0xab, 2), (0xad, 4), (0xb1, 5), (0xb6, 4), (0xba, 2), (0xbc, 5),
    (0xc1, 5), (0xc6, 4), (0xca, 3), (0xcd, 2), (0xcf, 2), (0xd1, 11), (0xdc, 4), (0xe0, 2),
    (0xe2, 4), (0xe6, 1), (0xe7, 2), (0xe9, 4), (0xed, 4), (0xf1, 2), (0xf3, 6), (0xf9, 5),
    (0xfe, 4), (0x102, 3), (0x105, 2), (0x107, 4), (0x10b, 3), (0x10e, 4), (0x112, 3), (0x115, 3),
    (0x118, 3), (0x11b, 3), (0x11e, 4), (0x122, 5), (0x127, 3), (0x12a, 5), (0x12f, 3), (0x132, 6),
    (0x138, 2), (0x13a, 4), (0x13e, 3), (0x141, 1), (0x142, 2), (0x144, 3), (0x147, 2), (0x149, 4),
    (0x14d, 11), (0x158, 8), (0x160, 4), (0x164, 3), (0x167, 4), (0x16b, 3), (0x16e, 4), (0x172, 3),
    (0x175, 2), (0x177, 4), (0x17b, 3), (0x17e, 5), (0x183, 5), (0x188, 5), (0x18d, 4), (0x191, 3),
    (0x194, 5), (0x199, 5), (0x19e, 5), (0x1a3, 3), (0x1a6, 5), (0x1ab, 5), (0x1b0, 3), (0x1b3, 4),
    (0x1b7, 5), (0x1bc, 5), (0x1c1, 5), (0x1c6, 3), (0x1c9, 3), (0x1cc, 3), (0x1cf, 3), (0x1d2, 4),
    (0x1d6, 1), (0x1d7, 2), (0x1d9, 3), (0x1dc, 2), (0x1de, 4), (0x1e2, 11), (0x1ed, 11),
    (0x1f8, 8), (0x200, 4), (0x204, 3), (0x207, 4), (0x20b, 3), (0x20e, 4), (0x212, 3), (0x215, 2),
    (0x217, 5), (0x21c, 5), (0x221, 3), (0x224, 3), (0x227, 5), (0x22c, 4), (0x230, 5), (0x235, 5),
    (0x23a, 3), (0x23d, 5), (0x242, 5), (0x247, 5), (0x24c, 5), (0x251, 3), (0x254, 5), (0x259, 5),
    (0x25e, 3), (0x261, 3), (0x264, 4), (0x268, 11), (0x273, 11), (0x27e, 2), (0x280, 4),
    (0x284, 3), (0x287, 4), (0x28b, 3), (0x28e, 4), (0x292, 3), (0x295, 2), (0x297, 5), (0x29c, 3),
    (0x29f, 3), (0x2a2, 5), (0x2a7, 3), (0x2aa, 5), (0x2af, 5), (0x2b4, 5), (0x2b9, 5), (0x2be, 3),
    (0x2c1, 3), (0x2c4, 4), (0x2c8, 11), (0x2d3, 11), (0x2de, 2), (0x2e0, 4), (0x2e4, 3),
    (0x2e7, 4), (0x2eb, 3), (0x2ee, 4), (0x2f2, 3), (0x2f5, 2), (0x2f7, 5), (0x2fc, 5), (0x301, 3),
    (0x304, 3), (0x307, 5), (0x30c, 4), (0x310, 5), (0x315, 3), (0x318, 5), (0x31d, 5), (0x322, 5),
    (0x327, 3), (0x32a, 3), (0x32d, 3), (0x330, 1), (0x331, 4), (0x335, 3), (0x338, 2), (0x33a, 3),
    (0x33d, 2), (0x33f, 4), (0x343, 11), (0x34e, 11), (0x359, 7), (0x360, 4), (0x364, 3),
    (0x367, 4), (0x36b, 3), (0x36e, 4), (0x372, 3), (0x375, 2), (0x377, 5), (0x37c, 5), (0x381, 3),
    (0x384, 3), (0x387, 4), (0x38b, 3), (0x38e, 4), (0x392, 5), (0x397, 4), (0x39b, 3), (0x39e, 3),
    (0x3a1, 4), (0x3a5, 3), (0x3a8, 11), (0x3b3, 11), (0x3be, 2), (0x3c0, 4), (0x3c4, 3),
    (0x3c7, 4), (0x3cb, 3), (0x3ce, 4), (0x3d2, 3), (0x3d5, 2), (0x3d7, 5), (0x3dc, 3), (0x3df, 3),
    (0x3e2, 4), (0x3e6, 4), (0x3ea, 5), (0x3ef, 4), (0x3f3, 3), (0x3f6, 3), (0x3f9, 3), (0x3fc, 4),
    (0x400, 4), (0x404, 3), (0x407, 4), (0x40b, 3), (0x40e, 4), (0x412, 3), (0x415, 2), (0x417, 3),
    (0x41a, 3), (0x41d, 5), (0x422, 5), (0x427, 2), (0x429, 5), (0x42e, 5), (0x433, 4), (0x437, 1),
    (0x438, 1), (0x439, 2), (0x43b, 2), (0x43d, 2), (0x43f, 2), (0x441, 1), (0x448, 5), (0x44d, 5),
    (0x452, 3), (0x455, 3), (0x458, 5), (0x45d, 4), (0x461, 2), (0x468, 5), (0x46d, 3), (0x470, 5),
    (0x475, 3), (0x478, 5), (0x47d, 5), (0x482, 3), (0x485, 5), (0x48a, 5), (0x48f, 3), (0x492, 5),
    (0x497, 5), (0x49c, 3), (0x49f, 5), (0x4a4, 5), (0x4a9, 3), (0x4ac, 5), (0x4b1, 5), (0x4b6, 5)]
  relocs := [⟨0x6f, .plt32, "malloc", (-4)⟩, ⟨0x78, .pc32, "GS", (-4)⟩,
    ⟨0xb2, .plt32, "malloc", (-4)⟩, ⟨0x123, .plt32, "malloc", (-4)⟩,
    ⟨0x1b8, .plt32, "malloc", (-4)⟩, ⟨0x243, .plt32, "malloc", (-4)⟩,
    ⟨0x2b0, .plt32, "malloc", (-4)⟩, ⟨0x31e, .plt32, "malloc", (-4)⟩,
    ⟨0x393, .plt32, "malloc", (-4)⟩, ⟨0x3eb, .plt32, "malloc", (-4)⟩,
    ⟨0x44e, .plt32, "malloc", (-4)⟩, ⟨0x471, .plt32, "malloc", (-4)⟩,
    ⟨0x47e, .plt32, "malloc", (-4)⟩, ⟨0x48b, .plt32, "malloc", (-4)⟩,
    ⟨0x498, .plt32, "malloc", (-4)⟩, ⟨0x4a5, .plt32, "malloc", (-4)⟩,
    ⟨0x4b2, .plt32, "malloc", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xf (.node 0x26 (.node 0x5d (.node 0xe0
    (.node 0x1d2 (.node 0x3f3 .nil .nil) .nil) (.node 0x2ee .nil .nil)) (.node 0x149 (.node 0x25e
    (.node 0x461 .nil .nil) .nil) (.node 0x372 .nil .nil))) (.node 0xa0 (.node 0x115 (.node 0x217
    (.node 0x429 .nil .nil) .nil) (.node 0x32d .nil .nil)) (.node 0x191 (.node 0x2a2
    (.node 0x4a9 .nil .nil) .nil) (.node 0x3b3 .nil .nil)))) (.node 0x41 (.node 0x81 (.node 0xf9
    (.node 0x1f8 (.node 0x40e .nil .nil) .nil) (.node 0x30c .nil .nil)) (.node 0x172 (.node 0x287
    (.node 0x485 .nil .nil) .nil) (.node 0x38e .nil .nil))) (.node 0xbc (.node 0x132 (.node 0x23a
    (.node 0x43f .nil .nil) .nil) (.node 0x343 .nil .nil)) (.node 0x1b3 (.node 0x2c4 .nil .nil)
    (.node 0x3d5 .nil .nil))))) (.node 0x1b (.node 0x33 (.node 0x6e (.node 0xe9 (.node 0x1dc
    (.node 0x400 .nil .nil) .nil) (.node 0x2fc .nil .nil)) (.node 0x164 (.node 0x273
    (.node 0x475 .nil .nil) .nil) (.node 0x381 .nil .nil))) (.node 0xad (.node 0x122 (.node 0x227
    (.node 0x438 .nil .nil) .nil) (.node 0x338 .nil .nil)) (.node 0x1a3 (.node 0x2b4 .nil .nil)
    (.node 0x3c7 .nil .nil)))) (.node 0x4e (.node 0x93 (.node 0x107 (.node 0x20b
    (.node 0x41a .nil .nil) .nil) (.node 0x31d .nil .nil)) (.node 0x17e (.node 0x295
    (.node 0x497 .nil .nil) .nil) (.node 0x39e .nil .nil))) (.node 0xcd (.node 0x141 (.node 0x24c
    (.node 0x452 .nil .nil) .nil) (.node 0x364 .nil .nil)) (.node 0x1c6 (.node 0x2e0 .nil .nil)
    (.node 0x3e2 .nil .nil)))))) (.node 0xb (.node 0x14 (.node 0x2d (.node 0x66 (.node 0xe6
    (.node 0x1d7 (.node 0x3f9 .nil .nil) .nil) (.node 0x2f5 .nil .nil)) (.node 0x158 (.node 0x264
    (.node 0x46d .nil .nil) .nil) (.node 0x377 .nil .nil))) (.node 0xa6 (.node 0x11b (.node 0x221
    (.node 0x433 .nil .nil) .nil) (.node 0x331 .nil .nil)) (.node 0x199 (.node 0x2aa
    (.node 0x4b1 .nil .nil) .nil) (.node 0x3c0 .nil .nil)))) (.node 0x47 (.node 0x87 (.node 0x102
    (.node 0x204 (.node 0x415 .nil .nil) .nil) (.node 0x315 .nil .nil)) (.node 0x177 (.node 0x28e
    (.node 0x48f .nil .nil) .nil) (.node 0x397 .nil .nil))) (.node 0xc6 (.node 0x13a (.node 0x242
    (.node 0x448 .nil .nil) .nil) (.node 0x359 .nil .nil)) (.node 0x1bc (.node 0x2d3 .nil .nil)
    (.node 0x3dc .nil .nil))))) (.node 0x22 (.node 0x3b (.node 0x76 (.node 0xf1 (.node 0x1e2
    (.node 0x407 .nil .nil) .nil) (.node 0x304 .nil .nil)) (.node 0x16b (.node 0x280
    (.node 0x47d .nil .nil) .nil) (.node 0x387 .nil .nil))) (.node 0xb6 (.node 0x12a (.node 0x230
    (.node 0x43b .nil .nil) .nil) (.node 0x33d .nil .nil)) (.node 0x1ab (.node 0x2be .nil .nil)
    (.node 0x3ce .nil .nil)))) (.node 0x56 (.node 0x9b (.node 0x10e (.node 0x212
    (.node 0x422 .nil .nil) .nil) (.node 0x327 .nil .nil)) (.node 0x188 (.node 0x29c
    (.node 0x49f .nil .nil) .nil) (.node 0x3a5 .nil .nil))) (.node 0xd1 (.node 0x144 (.node 0x254
    (.node 0x458 .nil .nil) .nil) (.node 0x36b .nil .nil)) (.node 0x1cc (.node 0x2e7 .nil .nil)
    (.node 0x3ea .nil .nil))))))) (.node 0x4 (.node 0x8 (.node 0x10 (.node 0x29 (.node 0x62
    (.node 0xe2 (.node 0x1d6 (.node 0x3f6 .nil .nil) .nil) (.node 0x2f2 .nil .nil)) (.node 0x14d
    (.node 0x261 (.node 0x468 .nil .nil) .nil) (.node 0x375 .nil .nil))) (.node 0xa2 (.node 0x118
    (.node 0x21c (.node 0x42e .nil .nil) .nil) (.node 0x330 .nil .nil)) (.node 0x194 (.node 0x2a7
    (.node 0x4ac .nil .nil) .nil) (.node 0x3be .nil .nil)))) (.node 0x45 (.node 0x84 (.node 0xfe
    (.node 0x200 (.node 0x412 .nil .nil) .nil) (.node 0x310 .nil .nil)) (.node 0x175 (.node 0x28b
    (.node 0x48a .nil .nil) .nil) (.node 0x392 .nil .nil))) (.node 0xc1 (.node 0x138 (.node 0x23d
    (.node 0x441 .nil .nil) .nil) (.node 0x34e .nil .nil)) (.node 0x1b7 (.node 0x2c8 .nil .nil)
    (.node 0x3d7 .nil .nil))))) (.node 0x1f (.node 0x36 (.node 0x73 (.node 0xed (.node 0x1de
    (.node 0x404 .nil .nil) .nil) (.node 0x301 .nil .nil)) (.node 0x167 (.node 0x27e
    (.node 0x478 .nil .nil) .nil) (.node 0x384 .nil .nil))) (.node 0xb1 (.node 0x127 (.node 0x22c
    (.node 0x439 .nil .nil) .nil) (.node 0x33a .nil .nil)) (.node 0x1a6 (.node 0x2b9 .nil .nil)
    (.node 0x3cb .nil .nil)))) (.node 0x53 (.node 0x98 (.node 0x10b (.node 0x20e
    (.node 0x41d .nil .nil) .nil) (.node 0x322 .nil .nil)) (.node 0x183 (.node 0x297
    (.node 0x49c .nil .nil) .nil) (.node 0x3a1 .nil .nil))) (.node 0xcf (.node 0x142 (.node 0x251
    (.node 0x455 .nil .nil) .nil) (.node 0x367 .nil .nil)) (.node 0x1c9 (.node 0x2e4 .nil .nil)
    (.node 0x3e6 .nil .nil)))))) (.node 0xe (.node 0x16 (.node 0x2f (.node 0x6b (.node 0xe7
    (.node 0x1d9 (.node 0x3fc .nil .nil) .nil) (.node 0x2f7 .nil .nil)) (.node 0x160 (.node 0x268
    (.node 0x470 .nil .nil) .nil) (.node 0x37c .nil .nil))) (.node 0xab (.node 0x11e (.node 0x224
    (.node 0x437 .nil .nil) .nil) (.node 0x335 .nil .nil)) (.node 0x19e (.node 0x2af
    (.node 0x4b6 .nil .nil) .nil) (.node 0x3c4 .nil .nil)))) (.node 0x4b (.node 0x8b (.node 0x105
    (.node 0x207 (.node 0x417 .nil .nil) .nil) (.node 0x318 .nil .nil)) (.node 0x17b (.node 0x292
    (.node 0x492 .nil .nil) .nil) (.node 0x39b .nil .nil))) (.node 0xca (.node 0x13e (.node 0x247
    (.node 0x44d .nil .nil) .nil) (.node 0x360 .nil .nil)) (.node 0x1c1 (.node 0x2de .nil .nil)
    (.node 0x3df .nil .nil))))) (.node 0x25 (.node 0x3f (.node 0x7c (.node 0xf3 (.node 0x1ed
    (.node 0x40b .nil .nil) .nil) (.node 0x307 .nil .nil)) (.node 0x16e (.node 0x284
    (.node 0x482 .nil .nil) .nil) (.node 0x38b .nil .nil))) (.node 0xba (.node 0x12f (.node 0x235
    (.node 0x43d .nil .nil) .nil) (.node 0x33f .nil .nil)) (.node 0x1b0 (.node 0x2c1 .nil .nil)
    (.node 0x3d2 .nil .nil)))) (.node 0x59 (.node 0x9c (.node 0x112 (.node 0x215
    (.node 0x427 .nil .nil) .nil) (.node 0x32a .nil .nil)) (.node 0x18d (.node 0x29f
    (.node 0x4a4 .nil .nil) .nil) (.node 0x3a8 .nil .nil))) (.node 0xdc (.node 0x147 (.node 0x259
    (.node 0x45d .nil .nil) .nil) (.node 0x36e .nil .nil)) (.node 0x1cf (.node 0x2eb .nil .nil)
    (.node 0x3ef .nil .nil))))))))
  firsts := (.node 0x0 (.node 0xc (.node 0x24 (.node 0x3f (.node 0x8f
    (.node 0x10c .nil .nil) .nil) (.node 0xda (.node 0x12c .nil .nil) .nil)) (.node 0x62
    (.node 0xb3 (.node 0x120 .nil .nil) .nil) (.node 0xf8 .nil .nil))) (.node 0x35 (.node 0x54
    (.node 0xa5 (.node 0x119 .nil .nil) .nil) (.node 0xe9 (.node 0x132 .nil .nil) .nil))
    (.node 0x79 (.node 0xc2 (.node 0x126 .nil .nil) .nil) (.node 0x103 .nil .nil)))) (.node 0x18
    (.node 0x2d (.node 0x4b (.node 0x9a (.node 0x10f .nil .nil) .nil) (.node 0xe1
    (.node 0x12f .nil .nil) .nil)) (.node 0x69 (.node 0xbb (.node 0x123 .nil .nil) .nil)
    (.node 0xfe .nil .nil))) (.node 0x3d (.node 0x58 (.node 0xac (.node 0x11b .nil .nil) .nil)
    (.node 0xf1 .nil .nil)) (.node 0x88 (.node 0xcc (.node 0x129 .nil .nil) .nil)
    (.node 0x10a .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (.node [2, 2, 2, 1, 2, 3, 1, 2, 1, 1, 2, 2]
    (.node [2, 2, 1, 2, 1, 2, 2, 1, 2] (.node [2, 2, 2, 2, 2, 3, 2, 3, 1, 2, 2, 1]
    (.node [2, 1, 2, 2, 1, 2, 1, 1, 2, 1, 3] (.node [2, 1, 1] .nil .nil) .nil)
    (.node [2, 1, 2, 2, 1, 2, 1] (.node [2, 1, 3] .nil .nil) .nil)) (.node [2, 1, 2, 2, 1, 2, 1]
    (.node [2, 2, 2, 2, 2, 1, 1, 1] (.node [1, 2, 3] .nil .nil) .nil)
    (.node [1, 2, 2, 2, 1, 3] .nil .nil))) (.node [2, 2, 2, 1, 2, 2, 4, 1] (.node [4, 2, 2, 1]
    (.node [2, 1, 2, 2, 1, 2, 1] (.node [2, 3] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 1, 1, 1]
    (.node [0] .nil .nil) .nil)) (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]
    (.node [2, 2, 2, 2, 1, 2, 2, 2, 1, 3] (.node [2, 1, 3] .nil .nil) .nil)
    (.node [2, 1, 2, 2, 1, 2, 1] .nil .nil)))) (.node [2, 2, 2, 1, 2, 2, 2, 1, 2, 2, 2, 3]
    (.node [2, 1, 3, 1, 1, 2, 2, 3] (.node [2, 2, 2, 2, 2, 2, 2, 1, 3]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]
    (.node [2, 1, 2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil) (.node [2, 1, 2, 2, 2, 2, 1, 3]
    (.node [2, 1, 3] .nil .nil) .nil)) (.node [2, 2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 3]
    (.node [2, 1, 2, 2, 1, 2, 1] (.node [2, 1, 3] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 1] .nil .nil))) (.node [1, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 1, 1]
    (.node [1, 2, 2, 1, 2, 1, 3] (.node [1, 2, 1, 1, 0] .nil .nil) .nil)
    (.node [2, 1, 2, 2, 1, 2, 1] .nil .nil)) (.node [2, 1, 2, 2, 1, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (.node [2, 1, 3] .nil .nil) .nil)
    (.node [2, 2] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc03ff1 (.node 0x6dff81ffc0de1b (.node 0x6dff81ffc0fffa
    (.node 0x6dff81ffc0fb7f (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0ffde
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc07c39
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc0fe7f .nil .nil)))
    (.node 0x6dff81ffc0fe39 (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc0fc39
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ffc0f839 (.node 0x6dff81ffc07f3e
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc0ffbf .nil .nil))))
    (.node 0x6dff81ffc0bff7 (.node 0x6dff81ffc0bffb (.node 0x6dff81ffc0ff76
    (.node 0x6dff81ffc0f039 (.node 0x6dff81ffc01fd6 .nil .nil) .nil) (.node 0x6dff81ffc0ffdf
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc07ffd
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc0feb9 .nil .nil)))
    (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0faf8 (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc07fd7 .nil .nil) .nil) (.node 0x6dff81ffc0fefe .nil .nil))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0be39 (.node 0x6dff81ffc0ff7f .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b41 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 31, RegMap.args (entryMap (live 41)) 55⟩)

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 303) (movR64R64Effect (π.pc code 303) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 303) (fun s => s.RIP = (π.pc code 303)) (movR64R64Effect (π.pc code 303) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 304) (ForAllInputs (DataStorePre (π.pc code 304) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x48)) s ((π.pc code 304) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 304) 0 (.sib 12 none 0 (.d8 0x48))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[0, 12]
    (.letOp (n := 58) (.out (π.pc code 305) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 306)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 305) (ForAllInputs (DataPushPre (π.pc code 305))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 306)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 306⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 41, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 300) (movR64R64Effect (π.pc code 300) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 300) (fun s => s.RIP = (π.pc code 300)) (movR64R64Effect (π.pc code 300) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 301) (ForAllInputs (DataStorePre (π.pc code 301) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x40)) s ((π.pc code 301) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 301) 0 (.sib 12 none 0 (.d8 0x40))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[0, 12]
    (.letOp (n := 58) (.out (π.pc code 302) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 303)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 302) (ForAllInputs (DataPushPre (π.pc code 302))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 303)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 303⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 40, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 297) (movR64R64Effect (π.pc code 297) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 297) (fun s => s.RIP = (π.pc code 297)) (movR64R64Effect (π.pc code 297) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 298) (ForAllInputs (DataStorePre (π.pc code 298) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x38)) s ((π.pc code 298) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 298) 0 (.sib 12 none 0 (.d8 0x38))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[0, 12]
    (.letOp (n := 58) (.out (π.pc code 299) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 300)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 299) (ForAllInputs (DataPushPre (π.pc code 299))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 300)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 300⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 39, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 294) (movR64R64Effect (π.pc code 294) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 294) (fun s => s.RIP = (π.pc code 294)) (movR64R64Effect (π.pc code 294) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 295) (ForAllInputs (DataStorePre (π.pc code 295) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x30)) s ((π.pc code 295) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 295) 0 (.sib 12 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[0, 12]
    (.letOp (n := 58) (.out (π.pc code 296) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 297)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 296) (ForAllInputs (DataPushPre (π.pc code 296))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 297)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 297⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 38, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 291) (movR64R64Effect (π.pc code 291) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (movR64R64Effect (π.pc code 291) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 292) (ForAllInputs (DataStorePre (π.pc code 292) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x28)) s ((π.pc code 292) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 292) 0 (.sib 12 none 0 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[0, 12]
    (.letOp (n := 58) (.out (π.pc code 293) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 294)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 293) (ForAllInputs (DataPushPre (π.pc code 293))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 294)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 294⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 37, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 288) (ForAllInputs (DataStorePre (π.pc code 288) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x20)) s ((π.pc code 288) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 288) 0 (.sib 12 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[0, 12]
    (.letOp (n := 56) (.out (π.pc code 289) (movR64R64Effect (π.pc code 289) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (movR64R64Effect (π.pc code 289) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.out (π.pc code 290) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 291)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 290) (ForAllInputs (DataPushPre (π.pc code 290))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 291)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 291⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 36, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 283) (ForAllInputs (DataStorePre (π.pc code 283) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 283) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 283) 14 (.base 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 56) (.out (π.pc code 284) (addR64R64Effect (π.pc code 284) 14 13) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 13] []) (.reg (.gpr 14))) #v[14, 13]
    (.letOp (n := 57) (.exec (π.pc code 284) (fun s => s.RIP = (π.pc code 284)) (addR64R64Effect (π.pc code 284) 14 13) (Reg.operands [.gpr 14, .gpr 13] [])) #v[14, 13]
    (.letOp (n := 58) (.exec (π.pc code 285) (ForAllInputs (DataStorePre (π.pc code 285) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 285) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 285) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 59) (.exec (π.pc code 286) (ForAllInputs (DataStorePre (π.pc code 286) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 286) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 286) 14 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 14, .gpr 0] [])) #v[56, 0]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 281) (movR32Imm32Effect (π.pc code 281) 5 7 0x10) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 281) (fun s => s.RIP = (π.pc code 281)) (movR32Imm32Effect (π.pc code 281) 5 7 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 282) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 283)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 282) (ForAllInputs (DataPushPre (π.pc code 282))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 283)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 283⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 34, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 271) (movR64M64Effect (π.pc code 271) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 271) (ForAllInputs (DataLoadPre (π.pc code 271) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 271) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 271) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 272) (ForAllInputs (DataStorePre (π.pc code 272) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x60)) s ((π.pc code 272) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 272) 0 (.sib 12 none 0 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 58) (.out (π.pc code 273) (addR64Imm8Effect (π.pc code 273) 4 0x58) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (addR64Imm8Effect (π.pc code 273) 4 0x58) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 274) (popR64Effect (π.pc code 274) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 274) (popR64Effect (π.pc code 274) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 274) (ForAllInputs (DataPopPre (π.pc code 274))) (popR64Effect (π.pc code 274) 1 3) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 275) (popR64Effect (π.pc code 275) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 275) (popR64Effect (π.pc code 275) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 275) (ForAllInputs (DataPopPre (π.pc code 275))) (popR64Effect (π.pc code 275) 1 5) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 276) (popR64Effect (π.pc code 276) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 276) (popR64Effect (π.pc code 276) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 276) (ForAllInputs (DataPopPre (π.pc code 276))) (popR64Effect (π.pc code 276) 2 12) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 277) (popR64Effect (π.pc code 277) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 277) (popR64Effect (π.pc code 277) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 277) (ForAllInputs (DataPopPre (π.pc code 277))) (popR64Effect (π.pc code 277) 2 13) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 278) (popR64Effect (π.pc code 278) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 278) (popR64Effect (π.pc code 278) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 278) (ForAllInputs (DataPopPre (π.pc code 278))) (popR64Effect (π.pc code 278) 2 14) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 279) (popR64Effect (π.pc code 279) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[73]
    (.letOp (n := 76) (.out (π.pc code 279) (popR64Effect (π.pc code 279) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 279) (ForAllInputs (DataPopPre (π.pc code 279))) (popR64Effect (π.pc code 279) 2 15) (Reg.operands [.gpr 4] [])) #v[73]
    (.letOp (n := 78) (.out (π.pc code 280) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[76]
    (.letOp (n := 79) (.out (π.pc code 280) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[76]
    (.letOp (n := 80) (.exec (π.pc code 280) (ForAllInputs (DataRetPre (π.pc code 280))) (retEffect) (Reg.operands [.gpr 4] [])) #v[76]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 60), (4, 79), (5, 63), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 66), (13, 69), (14, 72), (15, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81) (some ⟨78, by decide⟩))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 268) (cmpM8Imm8Effect (π.pc code 268) 5 (.sib 4 none 0 (.d8 0x2c)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 268) (ForAllInputs (DataLoadPre (π.pc code 268) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 268) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 268) 5 (.sib 4 none 0 (.d8 0x2c)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 269) (ForAllInputs (DataStorePre (π.pc code 269) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x50)) s ((π.pc code 269) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 269) 0 (.sib 12 none 0 (.d8 0x50))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[0, 12]
    (.letOp (n := 58) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 58) ⟨.local 33, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 266) (addR64R64Effect (π.pc code 266) 14 8) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 8] []) (.reg (.gpr 14))) #v[14, 8]
    (.letOp (n := 56) (.exec (π.pc code 266) (fun s => s.RIP = (π.pc code 266)) (addR64R64Effect (π.pc code 266) 14 8) (Reg.operands [.gpr 14, .gpr 8] [])) #v[14, 8]
    (.letOp (n := 57) (.out (π.pc code 267) (addR64R64Effect (π.pc code 267) 14 5) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 5] []) (.reg (.gpr 14))) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (addR64R64Effect (π.pc code 267) 14 5) (Reg.operands [.gpr 14, .gpr 5] [])) #v[55, 5]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 259) (leaR64Effect (π.pc code 259) 6 (.sib 1 (some 15) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1, .gpr 15] []) (.reg (.gpr 6))) #v[1, 15]
    (.letOp (n := 56) (.exec (π.pc code 259) (fun s => s.RIP = (π.pc code 259)) (leaR64Effect (π.pc code 259) 6 (.sib 1 (some 15) 0 .none)) (Reg.operands [.gpr 1, .gpr 15] [])) #v[1, 15]
    (.letOp (n := 57) (.exec (π.pc code 260) (ForAllInputs (DataStorePre (π.pc code 260) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 260) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 260) 1 (.base 2 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 58) (.out (π.pc code 261) (addR64Imm8Effect (π.pc code 261) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 261) (fun s => s.RIP = (π.pc code 261)) (addR64Imm8Effect (π.pc code 261) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.out (π.pc code 262) (addR64R64Effect (π.pc code 262) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 14]
    (.letOp (n := 61) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (addR64R64Effect (π.pc code 262) 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 14]
    (.letOp (n := 62) (.exec (π.pc code 263) (ForAllInputs (DataStorePre (π.pc code 263) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((π.pc code 263) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 263) 6 (.base 2 (.d8 0xf8))) (Reg.operands [.gpr 6, .gpr 2] [])) #v[55, 58]
    (.letOp (n := 63) (.out (π.pc code 264) (cmpR64R64Effect (π.pc code 264) 3 2) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 2] []) (.flag .ZF)) #v[3, 58]
    (.letOp (n := 64) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (cmpR64R64Effect (π.pc code 264) 3 2) (Reg.operands [.gpr 3, .gpr 2] [])) #v[3, 58]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 29, RegMap.args [(0, 0), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 254) (movR64M64Effect (π.pc code 254) 8 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 254) (ForAllInputs (DataLoadPre (π.pc code 254) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 254) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 254) 8 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 255) (movR64R64Effect (π.pc code 255) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 255) (fun s => s.RIP = (π.pc code 255)) (movR64R64Effect (π.pc code 255) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 256) (addR64R64Effect (π.pc code 256) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0] []) (.reg (.gpr 3))) #v[3, 0]
    (.letOp (n := 60) (.exec (π.pc code 256) (fun s => s.RIP = (π.pc code 256)) (addR64R64Effect (π.pc code 256) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 61) (.out (π.pc code 257) (movR64R64Effect (π.pc code 257) 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 257) (fun s => s.RIP = (π.pc code 257)) (movR64R64Effect (π.pc code 257) 1 8) (Reg.operands [.gpr 8] [])) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 258) (fun s => s.RIP = (π.pc code 258)) (fun _ => nopEffect (π.pc code 258) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 0), (1, 61), (2, 57), (3, 59), (4, 4), (5, 5), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 248) (ForAllInputs (DataStorePre (π.pc code 248) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x48)) s ((π.pc code 248) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 248) 9 (.sib 12 none 0 (.d8 0x48))) (Reg.operands [.gpr 9, .gpr 12] [])) #v[9, 12]
    (.letOp (n := 56) (.out (π.pc code 249) (addR64R64Effect (π.pc code 249) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 14] []) (.reg (.gpr 6))) #v[6, 14]
    (.letOp (n := 57) (.exec (π.pc code 249) (fun s => s.RIP = (π.pc code 249)) (addR64R64Effect (π.pc code 249) 6 14) (Reg.operands [.gpr 6, .gpr 14] [])) #v[6, 14]
    (.letOp (n := 58) (.out (π.pc code 250) (movR64R64Effect (π.pc code 250) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 59) (.exec (π.pc code 250) (fun s => s.RIP = (π.pc code 250)) (movR64R64Effect (π.pc code 250) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 60) (.out (π.pc code 251) (leaR64Effect (π.pc code 251) 8 (.sib 6 (some 5) 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 6, .gpr 5] []) (.reg (.gpr 8))) #v[56, 5]
    (.letOp (n := 61) (.exec (π.pc code 251) (fun s => s.RIP = (π.pc code 251)) (leaR64Effect (π.pc code 251) 8 (.sib 6 (some 5) 0 .none)) (Reg.operands [.gpr 6, .gpr 5] [])) #v[56, 5]
    (.letOp (n := 62) (.exec (π.pc code 252) (ForAllInputs (DataStorePre (π.pc code 252) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 252) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 252) 8 (.sib 4 none 0 .none)) (Reg.operands [.gpr 8, .gpr 4] [])) #v[60, 4]
    (.letOp (n := 63) (.out (π.pc code 253) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 254)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 253) (ForAllInputs (DataPushPre (π.pc code 253))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 254)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 254⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 56), (7, 58), (8, 60), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 28, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 241) (leaR64Effect (π.pc code 241) 0 (.sib 1 (some 15) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 15] []) (.reg (.gpr 0))) #v[1, 15]
    (.letOp (n := 56) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (leaR64Effect (π.pc code 241) 0 (.sib 1 (some 15) 0 .none)) (Reg.operands [.gpr 1, .gpr 15] [])) #v[1, 15]
    (.letOp (n := 57) (.exec (π.pc code 242) (ForAllInputs (DataStorePre (π.pc code 242) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 242) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 242) 1 (.base 2 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 58) (.out (π.pc code 243) (addR64Imm8Effect (π.pc code 243) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 243) (fun s => s.RIP = (π.pc code 243)) (addR64Imm8Effect (π.pc code 243) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.out (π.pc code 244) (addR64R64Effect (π.pc code 244) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 14]
    (.letOp (n := 61) (.exec (π.pc code 244) (fun s => s.RIP = (π.pc code 244)) (addR64R64Effect (π.pc code 244) 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 14]
    (.letOp (n := 62) (.exec (π.pc code 245) (ForAllInputs (DataStorePre (π.pc code 245) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((π.pc code 245) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 245) 0 (.base 2 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 58]
    (.letOp (n := 63) (.out (π.pc code 246) (cmpR64R64Effect (π.pc code 246) 7 2) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 2] []) (.flag .ZF)) #v[7, 58]
    (.letOp (n := 64) (.exec (π.pc code 246) (fun s => s.RIP = (π.pc code 246)) (cmpR64R64Effect (π.pc code 246) 7 2) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 58]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 26, RegMap.args [(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 27, RegMap.args [(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 233) (movR64M64Effect (π.pc code 233) 6 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 233) (ForAllInputs (DataLoadPre (π.pc code 233) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 233) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 233) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 234) (movR64R64Effect (π.pc code 234) 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 0] []) (.reg (.gpr 9))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (movR64R64Effect (π.pc code 234) 9 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 235) (movR64R64Effect (π.pc code 235) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 235) (fun s => s.RIP = (π.pc code 235)) (movR64R64Effect (π.pc code 235) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 236) (leaR64Effect (π.pc code 236) 7 (.sib 0 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 3] []) (.reg (.gpr 7))) #v[0, 3]
    (.letOp (n := 62) (.exec (π.pc code 236) (fun s => s.RIP = (π.pc code 236)) (leaR64Effect (π.pc code 236) 7 (.sib 0 (some 3) 0 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 63) (.out (π.pc code 237) (movR64R64Effect (π.pc code 237) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (movR64R64Effect (π.pc code 237) 1 6) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 65) (.exec (π.pc code 238) (fun s => s.RIP = (π.pc code 238)) (fun _ => nopEffect (π.pc code 238) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (fun _ => nopEffect (π.pc code 239) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (fun _ => nopEffect (π.pc code 240) 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 26, RegMap.args [(0, 0), (1, 63), (2, 59), (3, 3), (4, 4), (5, 5), (6, 55), (7, 61), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 225) (movR64M64Effect (π.pc code 225) 5 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 225) (ForAllInputs (DataLoadPre (π.pc code 225) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 225) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 225) 5 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 226) (ForAllInputs (DataStorePre (π.pc code 226) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x40)) s ((π.pc code 226) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 226) 7 (.sib 12 none 0 (.d8 0x40))) (Reg.operands [.gpr 7, .gpr 12] [])) #v[7, 12]
    (.letOp (n := 58) (.out (π.pc code 227) (addR64R64Effect (π.pc code 227) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 14] []) (.reg (.gpr 6))) #v[6, 14]
    (.letOp (n := 59) (.exec (π.pc code 227) (fun s => s.RIP = (π.pc code 227)) (addR64R64Effect (π.pc code 227) 6 14) (Reg.operands [.gpr 6, .gpr 14] [])) #v[6, 14]
    (.letOp (n := 60) (.out (π.pc code 228) (movR64R64Effect (π.pc code 228) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 228) (fun s => s.RIP = (π.pc code 228)) (movR64R64Effect (π.pc code 228) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 62) (.out (π.pc code 229) (imulR64R64Effect (π.pc code 229) 4 5 14) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 14] []) (.reg (.gpr 5))) #v[55, 14]
    (.letOp (n := 63) (.exec (π.pc code 229) (fun s => s.RIP = (π.pc code 229)) (imulR64R64Effect (π.pc code 229) 4 5 14) (Reg.operands [.gpr 5, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 64) (.out (π.pc code 230) (addR64R64Effect (π.pc code 230) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 5] []) (.reg (.gpr 6))) #v[58, 62]
    (.letOp (n := 65) (.exec (π.pc code 230) (fun s => s.RIP = (π.pc code 230)) (addR64R64Effect (π.pc code 230) 6 5) (Reg.operands [.gpr 6, .gpr 5] [])) #v[58, 62]
    (.letOp (n := 66) (.exec (π.pc code 231) (ForAllInputs (DataStorePre (π.pc code 231) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 231) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 231) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 6, .gpr 4] [])) #v[64, 4]
    (.letOp (n := 67) (.out (π.pc code 232) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 233)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 232) (ForAllInputs (DataPushPre (π.pc code 232))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 233)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 233⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 62), (6, 64), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 25, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 218) (leaR64Effect (π.pc code 218) 0 (.sib 1 (some 15) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 15] []) (.reg (.gpr 0))) #v[1, 15]
    (.letOp (n := 56) (.exec (π.pc code 218) (fun s => s.RIP = (π.pc code 218)) (leaR64Effect (π.pc code 218) 0 (.sib 1 (some 15) 0 .none)) (Reg.operands [.gpr 1, .gpr 15] [])) #v[1, 15]
    (.letOp (n := 57) (.exec (π.pc code 219) (ForAllInputs (DataStorePre (π.pc code 219) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 219) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 219) 1 (.base 2 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 58) (.out (π.pc code 220) (addR64Imm8Effect (π.pc code 220) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 220) (fun s => s.RIP = (π.pc code 220)) (addR64Imm8Effect (π.pc code 220) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.out (π.pc code 221) (addR64R64Effect (π.pc code 221) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 14] []) (.reg (.gpr 1))) #v[1, 14]
    (.letOp (n := 61) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (addR64R64Effect (π.pc code 221) 1 14) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 14]
    (.letOp (n := 62) (.exec (π.pc code 222) (ForAllInputs (DataStorePre (π.pc code 222) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((π.pc code 222) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 222) 0 (.base 2 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 58]
    (.letOp (n := 63) (.out (π.pc code 223) (cmpR64R64Effect (π.pc code 223) 2 8) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 8] []) (.flag .ZF)) #v[58, 8]
    (.letOp (n := 64) (.exec (π.pc code 223) (fun s => s.RIP = (π.pc code 223)) (cmpR64R64Effect (π.pc code 223) 2 8) (Reg.operands [.gpr 2, .gpr 8] [])) #v[58, 8]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 23, RegMap.args [(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 24, RegMap.args [(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 204) (movR64M64Effect (π.pc code 204) 6 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 204) (ForAllInputs (DataLoadPre (π.pc code 204) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 204) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 204) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 205) (movR64R64Effect (π.pc code 205) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (movR64R64Effect (π.pc code 205) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 206) (movR32R32Effect (π.pc code 206) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 206) (fun s => s.RIP = (π.pc code 206)) (movR32R32Effect (π.pc code 206) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.out (π.pc code 207) (movsxdR64R32Effect (π.pc code 207) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (movsxdR64R32Effect (π.pc code 207) 3 15 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 63) (.out (π.pc code 208) (cdqEffect (π.pc code 208) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (cdqEffect (π.pc code 208) 1) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 209) (leaR64Effect (π.pc code 209) 8 (.sib 7 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7, .gpr 3] []) (.reg (.gpr 8))) #v[57, 3]
    (.letOp (n := 66) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (leaR64Effect (π.pc code 209) 8 (.sib 7 (some 3) 0 .none)) (Reg.operands [.gpr 7, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 67) (.out (π.pc code 210) (movR64R64Effect (π.pc code 210) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 68) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (movR64R64Effect (π.pc code 210) 1 6) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 69) (.out (π.pc code 211) (idivR32Effect (π.pc code 211) 2 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[5, 63, 59]
    (.letOp (n := 70) (.exec (π.pc code 211) (DivPre (fun s => s.RIP = (π.pc code 211)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 5 : Operand 32).read s))) (idivR32Effect (π.pc code 211) 2 5) (Reg.operands [.gpr 5, .gpr 2, .gpr 0] [])) #v[5, 63, 59]
    (.letOp (n := 71) (.out (π.pc code 212) (movR64R64Effect (π.pc code 212) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 72) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (movR64R64Effect (π.pc code 212) 2 7) (Reg.operands [.gpr 7] [])) #v[57]
    (.letOp (n := 73) (.out (π.pc code 213) (cdqeEffect (π.pc code 213) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[69]
    (.letOp (n := 74) (.exec (π.pc code 213) (fun s => s.RIP = (π.pc code 213)) (cdqeEffect (π.pc code 213) 2) (Reg.operands [.gpr 0] [])) #v[69]
    (.letOp (n := 75) (.out (π.pc code 214) (leaR64Effect (π.pc code 214) 14 (.sib 15 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 15, .gpr 0] []) (.reg (.gpr 14))) #v[61, 73]
    (.letOp (n := 76) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (leaR64Effect (π.pc code 214) 14 (.sib 15 (some 0) 2 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[61, 73]
    (.letOp (n := 77) (.exec (π.pc code 215) (fun s => s.RIP = (π.pc code 215)) (fun _ => nopEffect (π.pc code 215) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 78) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (fun _ => nopEffect (π.pc code 216) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 79) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (fun _ => nopEffect (π.pc code 217) 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 73), (1, 67), (2, 71), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 65), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 75), (15, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩))))))))))))))))))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 194) (movR64M64Effect (π.pc code 194) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 194) (ForAllInputs (DataLoadPre (π.pc code 194) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 194) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 194) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 195) (movR64M64Effect (π.pc code 195) 6 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 195) (ForAllInputs (DataLoadPre (π.pc code 195) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 195) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 195) 6 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 196) (addR64R64Effect (π.pc code 196) 14 8) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 8] []) (.reg (.gpr 14))) #v[14, 8]
    (.letOp (n := 60) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (addR64R64Effect (π.pc code 196) 14 8) (Reg.operands [.gpr 14, .gpr 8] [])) #v[14, 8]
    (.letOp (n := 61) (.out (π.pc code 197) (movR64R64Effect (π.pc code 197) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (movR64R64Effect (π.pc code 197) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.exec (π.pc code 198) (ForAllInputs (DataStorePre (π.pc code 198) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x38)) s ((π.pc code 198) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 198) 9 (.sib 12 none 0 (.d8 0x38))) (Reg.operands [.gpr 9, .gpr 12] [])) #v[9, 12]
    (.letOp (n := 64) (.out (π.pc code 199) (movR32M32Effect (π.pc code 199) 15 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 199) (ForAllInputs (DataLoadPre (π.pc code 199) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 199) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 199) 15 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.out (π.pc code 200) (imulR32M32Effect (π.pc code 200) 5 15 (.base 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 0] []) (.reg (.gpr 15))) #v[64, 55]
    (.letOp (n := 67) (.exec (π.pc code 200) (ForAllInputs (DataLoadPre (π.pc code 200) (fun s => AddrMode.addr (.base 0 (.d8 0x4)) s ((π.pc code 200) + BitVec.ofNat 64 5)) 4)) (imulR32M32Effect (π.pc code 200) 5 15 (.base 0 (.d8 0x4))) (Reg.operands [.gpr 15, .gpr 0] [])) #v[64, 55]
    (.letOp (n := 68) (.out (π.pc code 201) (addR64R64Effect (π.pc code 201) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 14] []) (.reg (.gpr 6))) #v[57, 59]
    (.letOp (n := 69) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (addR64R64Effect (π.pc code 201) 6 14) (Reg.operands [.gpr 6, .gpr 14] [])) #v[57, 59]
    (.letOp (n := 70) (.exec (π.pc code 202) (ForAllInputs (DataStorePre (π.pc code 202) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 202) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 202) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[68, 4]
    (.letOp (n := 71) (.out (π.pc code 203) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 204)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 203) (ForAllInputs (DataPushPre (π.pc code 203))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 204)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.const ⟨64, π.pc code 204⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 71), (5, 5), (6, 68), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 187) (leaR64Effect (π.pc code 187) 1 (.sib 6 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 2] []) (.reg (.gpr 1))) #v[6, 2]
    (.letOp (n := 56) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (leaR64Effect (π.pc code 187) 1 (.sib 6 (some 2) 0 .none)) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 57) (.exec (π.pc code 188) (ForAllInputs (DataStorePre (π.pc code 188) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 188) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 188) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 0]
    (.letOp (n := 58) (.out (π.pc code 189) (addR64Imm8Effect (π.pc code 189) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (addR64Imm8Effect (π.pc code 189) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.out (π.pc code 190) (addR64R64Effect (π.pc code 190) 2 8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 8] []) (.reg (.gpr 2))) #v[2, 8]
    (.letOp (n := 61) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (addR64R64Effect (π.pc code 190) 2 8) (Reg.operands [.gpr 2, .gpr 8] [])) #v[2, 8]
    (.letOp (n := 62) (.exec (π.pc code 191) (ForAllInputs (DataStorePre (π.pc code 191) (fun s => AddrMode.addr (.base 0 (.d8 0xf8)) s ((π.pc code 191) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 191) 1 (.base 0 (.d8 0xf8))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 58]
    (.letOp (n := 63) (.out (π.pc code 192) (cmpR64R64Effect (π.pc code 192) 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[58, 7]
    (.letOp (n := 64) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (cmpR64R64Effect (π.pc code 192) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[58, 7]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 20, RegMap.args [(0, 58), (1, 55), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 21, RegMap.args [(0, 58), (1, 55), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 179) (movR64M64Effect (π.pc code 179) 6 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 179) (ForAllInputs (DataLoadPre (π.pc code 179) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 179) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 179) 6 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 180) (movR64M64Effect (π.pc code 180) 8 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 180) (ForAllInputs (DataLoadPre (π.pc code 180) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 180) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 180) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 181) (movR64R64Effect (π.pc code 181) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (movR64R64Effect (π.pc code 181) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 182) (movR64R64Effect (π.pc code 182) 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 0] []) (.reg (.gpr 9))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (movR64R64Effect (π.pc code 182) 9 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 183) (leaR64Effect (π.pc code 183) 7 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3, .gpr 0] []) (.reg (.gpr 7))) #v[3, 0]
    (.letOp (n := 64) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (leaR64Effect (π.pc code 183) 7 (.sib 3 (some 0) 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 65) (.exec (π.pc code 184) (fun s => s.RIP = (π.pc code 184)) (fun _ => nopEffect (π.pc code 184) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (fun _ => nopEffect (π.pc code 185) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (fun _ => nopEffect (π.pc code 186) 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 0), (2, 59), (3, 3), (4, 4), (5, 5), (6, 55), (7, 63), (8, 57), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 172) (ForAllInputs (DataStorePre (π.pc code 172) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x30)) s ((π.pc code 172) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 172) 11 (.sib 12 none 0 (.d8 0x30))) (Reg.operands [.gpr 11, .gpr 12] [])) #v[11, 12]
    (.letOp (n := 56) (.out (π.pc code 173) (addR64R64Effect (π.pc code 173) 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[14, 9]
    (.letOp (n := 57) (.exec (π.pc code 173) (fun s => s.RIP = (π.pc code 173)) (addR64R64Effect (π.pc code 173) 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[14, 9]
    (.letOp (n := 58) (.out (π.pc code 174) (movR64R64Effect (π.pc code 174) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 59) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (movR64R64Effect (π.pc code 174) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 175) (ForAllInputs (DataStorePre (π.pc code 175) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 175) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 175) 6 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 61) (.out (π.pc code 176) (addR64R64Effect (π.pc code 176) 14 10) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 10] []) (.reg (.gpr 14))) #v[56, 10]
    (.letOp (n := 62) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (addR64R64Effect (π.pc code 176) 14 10) (Reg.operands [.gpr 14, .gpr 10] [])) #v[56, 10]
    (.letOp (n := 63) (.exec (π.pc code 177) (ForAllInputs (DataStorePre (π.pc code 177) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 177) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 177) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 64) (.out (π.pc code 178) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 179)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 178) (ForAllInputs (DataPushPre (π.pc code 178))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 179)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 179⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 64), (5, 5), (6, 6), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 165) (leaR64Effect (π.pc code 165) 0 (.sib 15 (some 1) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15, .gpr 1] []) (.reg (.gpr 0))) #v[15, 1]
    (.letOp (n := 56) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (leaR64Effect (π.pc code 165) 0 (.sib 15 (some 1) 0 .none)) (Reg.operands [.gpr 15, .gpr 1] [])) #v[15, 1]
    (.letOp (n := 57) (.exec (π.pc code 166) (ForAllInputs (DataStorePre (π.pc code 166) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 166) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 166) 1 (.base 2 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 58) (.out (π.pc code 167) (addR64Imm8Effect (π.pc code 167) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (addR64Imm8Effect (π.pc code 167) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.out (π.pc code 168) (addR64R64Effect (π.pc code 168) 1 9) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 9] []) (.reg (.gpr 1))) #v[1, 9]
    (.letOp (n := 61) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (addR64R64Effect (π.pc code 168) 1 9) (Reg.operands [.gpr 1, .gpr 9] [])) #v[1, 9]
    (.letOp (n := 62) (.exec (π.pc code 169) (ForAllInputs (DataStorePre (π.pc code 169) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((π.pc code 169) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 169) 0 (.base 2 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 58]
    (.letOp (n := 63) (.out (π.pc code 170) (cmpR64R64Effect (π.pc code 170) 2 7) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 7] []) (.flag .ZF)) #v[58, 7]
    (.letOp (n := 64) (.exec (π.pc code 170) (fun s => s.RIP = (π.pc code 170)) (cmpR64R64Effect (π.pc code 170) 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[58, 7]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 17, RegMap.args [(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 18, RegMap.args [(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 154) (movR64M64Effect (π.pc code 154) 10 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 154) (ForAllInputs (DataLoadPre (π.pc code 154) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 154) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 154) 10 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 155) (movR64M64Effect (π.pc code 155) 6 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 155) (ForAllInputs (DataLoadPre (π.pc code 155) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 155) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 155) 6 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 156) (movR64R64Effect (π.pc code 156) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (movR64R64Effect (π.pc code 156) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 157) (movR64M64Effect (π.pc code 157) 9 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 157) (ForAllInputs (DataLoadPre (π.pc code 157) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 157) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 157) 9 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 158) (movR64M64Effect (π.pc code 158) 8 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 158) (ForAllInputs (DataLoadPre (π.pc code 158) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 158) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 158) 8 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 159) (movR64R64Effect (π.pc code 159) 11 0) (EffectPart.reads (.reg (.gpr 11)) [.gpr 0] []) (.reg (.gpr 11))) #v[0]
    (.letOp (n := 66) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movR64R64Effect (π.pc code 159) 11 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 67) (.out (π.pc code 160) (movR64R64Effect (π.pc code 160) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 68) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (movR64R64Effect (π.pc code 160) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 69) (.out (π.pc code 161) (leaR64Effect (π.pc code 161) 7 (.sib 3 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3, .gpr 0] []) (.reg (.gpr 7))) #v[3, 0]
    (.letOp (n := 70) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (leaR64Effect (π.pc code 161) 7 (.sib 3 (some 0) 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 71) (.exec (π.pc code 162) (fun s => s.RIP = (π.pc code 162)) (fun _ => nopEffect (π.pc code 162) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (fun _ => nopEffect (π.pc code 163) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 73) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (fun _ => nopEffect (π.pc code 164) 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 0), (1, 59), (2, 67), (3, 3), (4, 4), (5, 5), (6, 57), (7, 69), (8, 63), (9, 61), (10, 55), (11, 65), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 143) (movR64M64Effect (π.pc code 143) 10 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 143) (ForAllInputs (DataLoadPre (π.pc code 143) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 143) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 143) 10 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 144) (ForAllInputs (DataStorePre (π.pc code 144) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x28)) s ((π.pc code 144) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 144) 1 (.sib 12 none 0 (.d8 0x28))) (Reg.operands [.gpr 1, .gpr 12] [])) #v[1, 12]
    (.letOp (n := 58) (.out (π.pc code 145) (addR64R64Effect (π.pc code 145) 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 9] []) (.reg (.gpr 14))) #v[14, 9]
    (.letOp (n := 59) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (addR64R64Effect (π.pc code 145) 14 9) (Reg.operands [.gpr 14, .gpr 9] [])) #v[14, 9]
    (.letOp (n := 60) (.out (π.pc code 146) (movR64R64Effect (π.pc code 146) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (movR64R64Effect (π.pc code 146) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 147) (ForAllInputs (DataStorePre (π.pc code 147) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 147) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 147) 6 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 63) (.out (π.pc code 148) (imulR64R64Effect (π.pc code 148) 4 10 9) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 9] []) (.reg (.gpr 10))) #v[55, 9]
    (.letOp (n := 64) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (imulR64R64Effect (π.pc code 148) 4 10 9) (Reg.operands [.gpr 10, .gpr 9] [])) #v[55, 9]
    (.letOp (n := 65) (.exec (π.pc code 149) (ForAllInputs (DataStorePre (π.pc code 149) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 149) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 149) 8 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 66) (.exec (π.pc code 150) (ForAllInputs (DataStorePre (π.pc code 150) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 150) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 150) 9 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 9, .gpr 4] [])) #v[9, 4]
    (.letOp (n := 67) (.out (π.pc code 151) (addR64R64Effect (π.pc code 151) 14 10) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 10] []) (.reg (.gpr 14))) #v[58, 63]
    (.letOp (n := 68) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (addR64R64Effect (π.pc code 151) 14 10) (Reg.operands [.gpr 14, .gpr 10] [])) #v[58, 63]
    (.letOp (n := 69) (.exec (π.pc code 152) (ForAllInputs (DataStorePre (π.pc code 152) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 152) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 152) 10 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 70) (.out (π.pc code 153) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 154)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 153) (ForAllInputs (DataPushPre (π.pc code 153))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 154)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 154⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 70), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 63), (11, 11), (12, 12), (13, 13), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 16, kept := #v[], arity := rfl, guard := some (Fin.last 72) })))))))))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 136) (leaR64Effect (π.pc code 136) 0 (.sib 15 (some 7) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15, .gpr 7] []) (.reg (.gpr 0))) #v[15, 7]
    (.letOp (n := 56) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (leaR64Effect (π.pc code 136) 0 (.sib 15 (some 7) 0 .none)) (Reg.operands [.gpr 15, .gpr 7] [])) #v[15, 7]
    (.letOp (n := 57) (.exec (π.pc code 137) (ForAllInputs (DataStorePre (π.pc code 137) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 137) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 137) 7 (.base 2 .none)) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 2]
    (.letOp (n := 58) (.out (π.pc code 138) (addR64Imm8Effect (π.pc code 138) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (addR64Imm8Effect (π.pc code 138) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.out (π.pc code 139) (addR64R64Effect (π.pc code 139) 7 9) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 9] []) (.reg (.gpr 7))) #v[7, 9]
    (.letOp (n := 61) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (addR64R64Effect (π.pc code 139) 7 9) (Reg.operands [.gpr 7, .gpr 9] [])) #v[7, 9]
    (.letOp (n := 62) (.exec (π.pc code 140) (ForAllInputs (DataStorePre (π.pc code 140) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((π.pc code 140) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 140) 0 (.base 2 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 58]
    (.letOp (n := 63) (.out (π.pc code 141) (cmpR64R64Effect (π.pc code 141) 2 10) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 10] []) (.flag .ZF)) #v[58, 10]
    (.letOp (n := 64) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (cmpR64R64Effect (π.pc code 141) 2 10) (Reg.operands [.gpr 2, .gpr 10] [])) #v[58, 10]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 14, RegMap.args [(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 15, RegMap.args [(0, 55), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 121) (movR64M64Effect (π.pc code 121) 6 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 121) (ForAllInputs (DataLoadPre (π.pc code 121) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 121) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 121) 6 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 122) (movR64M64Effect (π.pc code 122) 8 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 122) (ForAllInputs (DataLoadPre (π.pc code 122) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 122) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 122) 8 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 123) (movR64R64Effect (π.pc code 123) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (movR64R64Effect (π.pc code 123) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 124) (movR64R64Effect (π.pc code 124) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (movR64R64Effect (π.pc code 124) 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 125) (movR32R32Effect (π.pc code 125) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 64) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (movR32R32Effect (π.pc code 125) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 65) (.out (π.pc code 126) (movsxdR64R32Effect (π.pc code 126) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 66) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movsxdR64R32Effect (π.pc code 126) 3 15 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 67) (.out (π.pc code 127) (leaR64Effect (π.pc code 127) 10 (.sib 3 (some 1) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 3, .gpr 1] []) (.reg (.gpr 10))) #v[3, 61]
    (.letOp (n := 68) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (leaR64Effect (π.pc code 127) 10 (.sib 3 (some 1) 0 .none)) (Reg.operands [.gpr 3, .gpr 1] [])) #v[3, 61]
    (.letOp (n := 69) (.out (π.pc code 128) (cdqEffect (π.pc code 128) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 70) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (cdqEffect (π.pc code 128) 1) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 71) (.out (π.pc code 129) (idivR32Effect (π.pc code 129) 2 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[5, 69, 63]
    (.letOp (n := 72) (.exec (π.pc code 129) (DivPre (fun s => s.RIP = (π.pc code 129)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 5 : Operand 32).read s))) (idivR32Effect (π.pc code 129) 2 5) (Reg.operands [.gpr 5, .gpr 2, .gpr 0] [])) #v[5, 69, 63]
    (.letOp (n := 73) (.out (π.pc code 130) (movR64R64Effect (π.pc code 130) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 74) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (movR64R64Effect (π.pc code 130) 2 1) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 75) (.out (π.pc code 131) (cdqeEffect (π.pc code 131) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (cdqeEffect (π.pc code 131) 2) (Reg.operands [.gpr 0] [])) #v[71]
    (.letOp (n := 77) (.out (π.pc code 132) (leaR64Effect (π.pc code 132) 9 (.sib 15 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 15, .gpr 0] []) (.reg (.gpr 9))) #v[65, 75]
    (.letOp (n := 78) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (leaR64Effect (π.pc code 132) 9 (.sib 15 (some 0) 2 .none)) (Reg.operands [.gpr 15, .gpr 0] [])) #v[65, 75]
    (.letOp (n := 79) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (fun _ => nopEffect (π.pc code 133) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 80) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (fun _ => nopEffect (π.pc code 134) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 81) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (fun _ => nopEffect (π.pc code 135) 8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 75), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 55), (7, 59), (8, 57), (9, 77), (10, 67), (11, 11), (12, 12), (13, 13), (14, 14), (15, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 105) (leaR32Effect (π.pc code 105) 4 0 (.base 15 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (leaR32Effect (π.pc code 105) 4 0 (.base 15 (.d8 0xff))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 106) (addR64R64Effect (π.pc code 106) 14 8) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 8] []) (.reg (.gpr 14))) #v[14, 8]
    (.letOp (n := 58) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (addR64R64Effect (π.pc code 106) 14 8) (Reg.operands [.gpr 14, .gpr 8] [])) #v[14, 8]
    (.letOp (n := 59) (.out (π.pc code 107) (movR32M32Effect (π.pc code 107) 15 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 107) (ForAllInputs (DataLoadPre (π.pc code 107) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 107) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 107) 15 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 108) (ForAllInputs (DataStorePre (π.pc code 108) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x20)) s ((π.pc code 108) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 108) 7 (.sib 12 none 0 (.d8 0x20))) (Reg.operands [.gpr 7, .gpr 12] [])) #v[7, 12]
    (.letOp (n := 62) (.exec (π.pc code 109) (ForAllInputs (DataStorePre (π.pc code 109) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 109) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 109) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 63) (.out (π.pc code 110) (imulR64R64Effect (π.pc code 110) 4 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[55, 8]
    (.letOp (n := 64) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (imulR64R64Effect (π.pc code 110) 4 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[55, 8]
    (.letOp (n := 65) (.out (π.pc code 111) (movR64R64Effect (π.pc code 111) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 66) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (movR64R64Effect (π.pc code 111) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 67) (.exec (π.pc code 112) (ForAllInputs (DataStorePre (π.pc code 112) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 112) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 112) 6 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 68) (.exec (π.pc code 113) (ForAllInputs (DataStorePre (π.pc code 113) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 113) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 113) 8 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 69) (.exec (π.pc code 114) (ForAllInputs (DataStorePre (π.pc code 114) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 114) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 114) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 70) (.out (π.pc code 115) (addR64R64Effect (π.pc code 115) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 0] []) (.reg (.gpr 14))) #v[57, 63]
    (.letOp (n := 71) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (addR64R64Effect (π.pc code 115) 14 0) (Reg.operands [.gpr 14, .gpr 0] [])) #v[57, 63]
    (.letOp (n := 72) (.out (π.pc code 116) (movR64M64Effect (π.pc code 116) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 73) (.exec (π.pc code 116) (ForAllInputs (DataLoadPre (π.pc code 116) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 116) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 116) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 74) (.out (π.pc code 117) (imulR32M32Effect (π.pc code 117) 5 15 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 0] []) (.reg (.gpr 15))) #v[59, 72]
    (.letOp (n := 75) (.exec (π.pc code 117) (ForAllInputs (DataLoadPre (π.pc code 117) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 117) + BitVec.ofNat 64 5)) 4)) (imulR32M32Effect (π.pc code 117) 5 15 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 15, .gpr 0] [])) #v[59, 72]
    (.letOp (n := 76) (.out (π.pc code 118) (movR32M32LowEffect (π.pc code 118) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 77) (.exec (π.pc code 118) (ForAllInputs (DataLoadPre (π.pc code 118) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 118) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 118) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 78) (.out (π.pc code 119) (imulR32R32Effect (π.pc code 119) 4 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 0] []) (.reg (.gpr 15))) #v[74, 76]
    (.letOp (n := 79) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (imulR32R32Effect (π.pc code 119) 4 15 0) (Reg.operands [.gpr 15, .gpr 0] [])) #v[74, 76]
    (.letOp (n := 80) (.out (π.pc code 120) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 121)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 81) (.exec (π.pc code 120) (ForAllInputs (DataPushPre (π.pc code 120))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 121)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 82) (.const ⟨64, π.pc code 121⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 76), (1, 1), (2, 2), (3, 3), (4, 80), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 70), (15, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 83⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 82) })))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 98) (leaR64Effect (π.pc code 98) 0 (.sib 6 (some 1) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 1] []) (.reg (.gpr 0))) #v[6, 1]
    (.letOp (n := 56) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (leaR64Effect (π.pc code 98) 0 (.sib 6 (some 1) 0 .none)) (Reg.operands [.gpr 6, .gpr 1] [])) #v[6, 1]
    (.letOp (n := 57) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 99) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 99) 1 (.base 2 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 58) (.out (π.pc code 100) (addR64Imm8Effect (π.pc code 100) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (addR64Imm8Effect (π.pc code 100) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.out (π.pc code 101) (addR64R64Effect (π.pc code 101) 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 8] []) (.reg (.gpr 1))) #v[1, 8]
    (.letOp (n := 61) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (addR64R64Effect (π.pc code 101) 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[1, 8]
    (.letOp (n := 62) (.exec (π.pc code 102) (ForAllInputs (DataStorePre (π.pc code 102) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((π.pc code 102) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 102) 0 (.base 2 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 58]
    (.letOp (n := 63) (.out (π.pc code 103) (cmpR64R64Effect (π.pc code 103) 2 10) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 10] []) (.flag .ZF)) #v[58, 10]
    (.letOp (n := 64) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (cmpR64R64Effect (π.pc code 103) 2 10) (Reg.operands [.gpr 2, .gpr 10] [])) #v[58, 10]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 11, RegMap.args [(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 12, RegMap.args [(0, 55), (1, 60), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (movR32R32Effect (π.pc code 88) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (movR32R32Effect (π.pc code 88) 2 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 89) (leaR64Effect (π.pc code 89) 10 (.sib 3 (some 7) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 3, .gpr 7] []) (.reg (.gpr 10))) #v[3, 7]
    (.letOp (n := 58) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (leaR64Effect (π.pc code 89) 10 (.sib 3 (some 7) 0 .none)) (Reg.operands [.gpr 3, .gpr 7] [])) #v[3, 7]
    (.letOp (n := 59) (.out (π.pc code 90) (movR64R64Effect (π.pc code 90) 1 14) (EffectPart.reads (.reg (.gpr 1)) [.gpr 14] []) (.reg (.gpr 1))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movR64R64Effect (π.pc code 90) 1 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 91) (cdqEffect (π.pc code 91) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (cdqEffect (π.pc code 91) 1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 92) (idivR32Effect (π.pc code 92) 2 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[5, 61, 55]
    (.letOp (n := 64) (.exec (π.pc code 92) (DivPre (fun s => s.RIP = (π.pc code 92)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 5 : Operand 32).read s))) (idivR32Effect (π.pc code 92) 2 5) (Reg.operands [.gpr 5, .gpr 2, .gpr 0] [])) #v[5, 61, 55]
    (.letOp (n := 65) (.out (π.pc code 93) (movR64R64Effect (π.pc code 93) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (movR64R64Effect (π.pc code 93) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 67) (.out (π.pc code 94) (cdqeEffect (π.pc code 94) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (cdqeEffect (π.pc code 94) 2) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 95) (leaR64Effect (π.pc code 95) 8 (.sib 6 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 6, .gpr 0] []) (.reg (.gpr 8))) #v[6, 67]
    (.letOp (n := 70) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (leaR64Effect (π.pc code 95) 8 (.sib 6 (some 0) 2 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 67]
    (.letOp (n := 71) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (fun _ => nopEffect (π.pc code 96) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (fun _ => nopEffect (π.pc code 97) 8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 67), (1, 59), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 69), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (testR32R32Effect (π.pc code 84) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 56) (.out (π.pc code 84) (testR32R32Effect (π.pc code 84) 3 15 15) (EffectPart.reads (.flag .SF) [.gpr 15, .gpr 15] []) (.flag .SF)) #v[15, 15]
    (.letOp (n := 57) (.out (π.pc code 84) (testR32R32Effect (π.pc code 84) 3 15 15) (EffectPart.reads (.flag .OF) [.gpr 15, .gpr 15] []) (.flag .OF)) #v[15, 15]
    (.letOp (n := 58) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (testR32R32Effect (π.pc code 84) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.letOp (n := 59) (.out (π.pc code 85) (movsxdR64M32Effect (π.pc code 85) 5 6 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 85) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 85) 5 6 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 86) (movR64R64Effect (π.pc code 86) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (movR64R64Effect (π.pc code 86) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 63) ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (movR32M32LowEffect (π.pc code 75) 0 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 75) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 75) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 76) (movsxdR64R32Effect (π.pc code 76) 3 3 15) (EffectPart.reads (.reg (.gpr 3)) [.gpr 15] []) (.reg (.gpr 3))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movsxdR64R32Effect (π.pc code 76) 3 3 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 77) (shlR64Effect (π.pc code 77) 4 3 4) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (shlR64Effect (π.pc code 77) 4 3 4) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 78) (imulR32R32Effect (π.pc code 78) 3 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[6, 55]
    (.letOp (n := 62) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (imulR32R32Effect (π.pc code 78) 3 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 55]
    (.letOp (n := 63) (.out (π.pc code 79) (movR32M32LowEffect (π.pc code 79) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 79) (ForAllInputs (DataLoadPre (π.pc code 79) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 79) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 79) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 80) (movR64R64Effect (π.pc code 80) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[59]
    (.letOp (n := 66) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (movR64R64Effect (π.pc code 80) 7 3) (Reg.operands [.gpr 3] [])) #v[59]
    (.letOp (n := 67) (.out (π.pc code 81) (imulR32R32Effect (π.pc code 81) 3 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[61, 63]
    (.letOp (n := 68) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (imulR32R32Effect (π.pc code 81) 3 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[61, 63]
    (.letOp (n := 69) (.exec (π.pc code 82) (ForAllInputs (DataStorePre (π.pc code 82) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 82) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 82) 6 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[67, 4]
    (.letOp (n := 70) (.out (π.pc code 83) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 84)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 83) (ForAllInputs (DataPushPre (π.pc code 83))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 84)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 84⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 63), (1, 1), (2, 2), (3, 59), (4, 70), (5, 5), (6, 67), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 72) })))))))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 63) (movR32R32Effect (π.pc code 63) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (movR32R32Effect (π.pc code 63) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 64) (pxorXmmXmmEffect (π.pc code 64) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (pxorXmmXmmEffect (π.pc code 64) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 59) (.out (π.pc code 65) (cdqEffect (π.pc code 65) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (cdqEffect (π.pc code 65) 1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 66) (idivR32Effect (π.pc code 66) 2 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[5, 59, 55]
    (.letOp (n := 62) (.exec (π.pc code 66) (DivPre (fun s => s.RIP = (π.pc code 66)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 5 : Operand 32).read s))) (idivR32Effect (π.pc code 66) 2 5) (Reg.operands [.gpr 5, .gpr 2, .gpr 0] [])) #v[5, 59, 55]
    (.letOp (n := 63) (.out (π.pc code 67) (movsxR32M8Effect (π.pc code 67) 4 2 (.sib 3 (some 1) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3, .gpr 1] []) (.reg (.gpr 2))) #v[3, 1]
    (.letOp (n := 64) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.sib 3 (some 1) 0 .none) s ((π.pc code 67) + BitVec.ofNat 64 4)) 1)) (movsxR32M8Effect (π.pc code 67) 4 2 (.sib 3 (some 1) 0 .none)) (Reg.operands [.gpr 3, .gpr 1] [])) #v[3, 1]
    (.letOp (n := 65) (.out (π.pc code 68) (cvtsi2ssXmmR32Effect (π.pc code 68) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .gpr 2, .mxcsr] []) (.reg (.mxcsr))) #v[57, 63, 39]
    (.letOp (n := 66) (.out (π.pc code 68) (cvtsi2ssXmmR32Effect (π.pc code 68) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .gpr 2, .mxcsr] []) (.reg (.xmm 0))) #v[57, 63, 39]
    (.letOp (n := 67) (.exec (π.pc code 68) (FpMasked (fun s => s.RIP = (π.pc code 68))) (cvtsi2ssXmmR32Effect (π.pc code 68) 4 0 2) (Reg.operands [.xmm 0, .gpr 2, .mxcsr] [])) #v[57, 63, 39]
    (.letOp (n := 68) (.out (π.pc code 69) (cdqeEffect (π.pc code 69) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 69) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (cdqeEffect (π.pc code 69) 2) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 70) (.out (π.pc code 70) (mulssXmmM32Effect (π.pc code 70) 6 0 (.sib 8 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 8, .gpr 0] []) (.reg (.mxcsr))) #v[66, 65, 8, 68]
    (.letOp (n := 71) (.out (π.pc code 70) (mulssXmmM32Effect (π.pc code 70) 6 0 (.sib 8 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 8, .gpr 0] []) (.reg (.xmm 0))) #v[66, 65, 8, 68]
    (.letOp (n := 72) (.exec (π.pc code 70) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 70) (fun s => AddrMode.addr (.sib 8 (some 0) 2 .none) s ((π.pc code 70) + BitVec.ofNat 64 6)) 4))) (mulssXmmM32Effect (π.pc code 70) 6 0 (.sib 8 (some 0) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 8, .gpr 0] [])) #v[66, 65, 8, 68]
    (.letOp (n := 73) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.sib 7 (some 1) 2 .none) s ((π.pc code 71) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 71) 5 0 (.sib 7 (some 1) 2 .none)) (Reg.operands [.xmm 0, .gpr 7, .gpr 1] [])) #v[71, 7, 1]
    (.letOp (n := 74) (.out (π.pc code 72) (addR64Imm8Effect (π.pc code 72) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 75) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (addR64Imm8Effect (π.pc code 72) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 76) (.out (π.pc code 73) (cmpR64R64Effect (π.pc code 73) 13 1) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 1] []) (.flag .ZF)) #v[13, 74]
    (.letOp (n := 77) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (cmpR64R64Effect (π.pc code 73) 13 1) (Reg.operands [.gpr 13, .gpr 1] [])) #v[13, 74]
    (.letOp (n := 78) (.pure (condOp 5)) #v[76]
    (.terminate (.condBr (Fin.last 78) ⟨.local 7, RegMap.args [(0, 68), (1, 74), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (22, 22), (23, 71), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩ ⟨.local 8, RegMap.args [(0, 68), (1, 74), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 76), (22, 22), (23, 71), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 70), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (fun _ => nopEffect (π.pc code 61) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (fun _ => nopEffect (π.pc code 62) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movR32M32LowEffect (π.pc code 53) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 53) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 53) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 54) (xorR32R32Effect (π.pc code 54) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (xorR32R32Effect (π.pc code 54) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 55) (movR64M64Effect (π.pc code 55) 8 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 55) (ForAllInputs (DataLoadPre (π.pc code 55) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 55) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 55) 8 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 56) (ForAllInputs (DataStorePre (π.pc code 56) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 56) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 56) 0 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[0, 12]
    (.letOp (n := 62) (.out (π.pc code 57) (movR32M32LowEffect (π.pc code 57) 6 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 57) (ForAllInputs (DataLoadPre (π.pc code 57) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 57) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 57) 6 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 58) (movR64R64Effect (π.pc code 58) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 65) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR64R64Effect (π.pc code 58) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 66) (.out (π.pc code 59) (testR32R32Effect (π.pc code 59) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 67) (.out (π.pc code 59) (testR32R32Effect (π.pc code 59) 2 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 68) (.out (π.pc code 59) (testR32R32Effect (π.pc code 59) 2 2 2) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 2] []) (.flag .OF)) #v[55, 55]
    (.letOp (n := 69) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (testR32R32Effect (π.pc code 59) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 70) (.pure (condOp 14)) #v[66, 67, 68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 8, RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 62), (7, 64), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (20, 67), (21, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 62), (7, 64), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (20, 67), (21, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (cdqEffect (π.pc code 45) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (cdqEffect (π.pc code 45) 1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 46) (ForAllInputs (DataStorePre (π.pc code 46) (fun s => AddrMode.addr (.base 6 (.d8 0x8)) s ((π.pc code 46) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 46) 8 (.base 6 (.d8 0x8))) (Reg.operands [.gpr 8, .gpr 6] [])) #v[8, 6]
    (.letOp (n := 58) (.out (π.pc code 47) (idivR32Effect (π.pc code 47) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[5, 55, 0]
    (.letOp (n := 59) (.out (π.pc code 47) (idivR32Effect (π.pc code 47) 2 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[5, 55, 0]
    (.letOp (n := 60) (.exec (π.pc code 47) (DivPre (fun s => s.RIP = (π.pc code 47)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 5 : Operand 32).read s))) (idivR32Effect (π.pc code 47) 2 5) (Reg.operands [.gpr 5, .gpr 2, .gpr 0] [])) #v[5, 55, 0]
    (.letOp (n := 61) (.exec (π.pc code 48) (ForAllInputs (DataStorePre (π.pc code 48) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 48) 6 (.sib 12 none 0 .none)) (Reg.operands [.gpr 6, .gpr 12] [])) #v[6, 12]
    (.letOp (n := 62) (.exec (π.pc code 49) (ForAllInputs (DataStorePre (π.pc code 49) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 49) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 49) 8 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 63) (.out (π.pc code 50) (cdqeEffect (π.pc code 50) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (cdqeEffect (π.pc code 50) 2) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 51) (leaR64Effect (π.pc code 51) 14 (.sib 8 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 8, .gpr 0] []) (.reg (.gpr 14))) #v[8, 63]
    (.letOp (n := 66) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (leaR64Effect (π.pc code 51) 14 (.sib 8 (some 0) 2 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 63]
    (.letOp (n := 67) (.out (π.pc code 52) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 53)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 52) (ForAllInputs (DataPushPre (π.pc code 52))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 53)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 53⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 63), (1, 1), (2, 58), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 65), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (movsxdR64R32Effect (π.pc code 36) 3 13 14) (EffectPart.reads (.reg (.gpr 13)) [.gpr 14] []) (.reg (.gpr 13))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movsxdR64R32Effect (π.pc code 36) 3 13 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 37) (movR32M32LowEffect (π.pc code 37) 5 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 37) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 37) 5 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 38) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 38) 14 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 14, .gpr 4] [])) #v[14, 4]
    (.letOp (n := 60) (.out (π.pc code 39) (movR64R64Effect (π.pc code 39) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64R64Effect (π.pc code 39) 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 40) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 40) 3 (.base 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 63) (.out (π.pc code 41) (leaR64Effect (π.pc code 41) 8 (.sib 3 (some 13) 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 3, .gpr 13] []) (.reg (.gpr 8))) #v[3, 55]
    (.letOp (n := 64) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (leaR64Effect (π.pc code 41) 8 (.sib 3 (some 13) 0 .none)) (Reg.operands [.gpr 3, .gpr 13] [])) #v[3, 55]
    (.letOp (n := 65) (.out (π.pc code 42) (leaR64Effect (π.pc code 42) 7 (.abs (some 13) 2 0x0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (leaR64Effect (π.pc code 42) 7 (.abs (some 13) 2 0x0)) (Reg.operands [.gpr 13] [])) #v[55]
    (.letOp (n := 67) (.exec (π.pc code 43) (ForAllInputs (DataStorePre (π.pc code 43) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 43) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 43) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 68) (.out (π.pc code 44) (movR64R64Effect (π.pc code 44) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 69) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR64R64Effect (π.pc code 44) 0 13) (Reg.operands [.gpr 13] [])) #v[55]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 68), (1, 1), (3, 3), (4, 4), (5, 57), (6, 60), (7, 65), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (cdqeEffect (π.pc code 24) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (cdqeEffect (π.pc code 24) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 25) (shlR64Effect (π.pc code 25) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (shlR64Effect (π.pc code 25) 4 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 26) (addR64R64Effect (π.pc code 26) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0] []) (.reg (.gpr 7))) #v[7, 57]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64R64Effect (π.pc code 26) 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 57]
    (.letOp (n := 61) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x18)) s ((π.pc code 27) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 27) 7 (.sib 12 none 0 (.d8 0x18))) (Reg.operands [.gpr 7, .gpr 12] [])) #v[59, 12]
    (.letOp (n := 62) (.out (π.pc code 28) (addR64R64Effect (π.pc code 28) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0] []) (.reg (.gpr 7))) #v[59, 57]
    (.letOp (n := 63) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (addR64R64Effect (π.pc code 28) 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[59, 57]
    (.letOp (n := 64) (.out (π.pc code 29) (movsxdR64R32Effect (π.pc code 29) 3 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 65) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movsxdR64R32Effect (π.pc code 29) 3 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 66) (.out (π.pc code 30) (imulR32M32Effect (π.pc code 30) 4 6 (.base 1 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1] []) (.reg (.gpr 6))) #v[6, 1]
    (.letOp (n := 67) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.base 1 (.d8 0x14)) s ((π.pc code 30) + BitVec.ofNat 64 4)) 4)) (imulR32M32Effect (π.pc code 30) 4 6 (.base 1 (.d8 0x14))) (Reg.operands [.gpr 6, .gpr 1] [])) #v[6, 1]
    (.letOp (n := 68) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x58)) s ((π.pc code 31) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 31) 7 (.sib 12 none 0 (.d8 0x58))) (Reg.operands [.gpr 7, .gpr 12] [])) #v[62, 12]
    (.letOp (n := 69) (.out (π.pc code 32) (leaR64Effect (π.pc code 32) 3 (.sib 7 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7, .gpr 0] []) (.reg (.gpr 3))) #v[62, 64]
    (.letOp (n := 70) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (leaR64Effect (π.pc code 32) 3 (.sib 7 (some 0) 2 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[62, 64]
    (.letOp (n := 71) (.out (π.pc code 33) (movR32Imm32Effect (π.pc code 33) 5 7 0x10) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 72) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR32Imm32Effect (π.pc code 33) 5 7 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 73) (.out (π.pc code 34) (movR32R32Effect (π.pc code 34) 3 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[66]
    (.letOp (n := 74) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32R32Effect (π.pc code 34) 3 14 6) (Reg.operands [.gpr 6] [])) #v[66]
    (.letOp (n := 75) (.out (π.pc code 35) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 36)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 76) (.exec (π.pc code 35) (ForAllInputs (DataPushPre (π.pc code 35))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 36)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 77) (.const ⟨64, π.pc code 36⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 64), (1, 1), (2, 2), (3, 69), (4, 75), (5, 5), (6, 66), (7, 71), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 73), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 77) }))))))))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 1 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 13) (movR32M32LowEffect (π.pc code 13) 6 (.base 6 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.base 6 (.d8 0xc)) s ((π.pc code 13) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 13) 6 (.base 6 (.d8 0xc))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 14) (cdqEffect (π.pc code 14) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (cdqEffect (π.pc code 14) 1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 15) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 15) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 62) (.out (π.pc code 16) (movR32M32Effect (π.pc code 16) 15 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 1] []) (.reg (.gpr 15))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 16) 15 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 64) (.out (π.pc code 17) (idivR32Effect (π.pc code 17) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[57, 59, 0]
    (.letOp (n := 65) (.out (π.pc code 17) (idivR32Effect (π.pc code 17) 2 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[57, 59, 0]
    (.letOp (n := 66) (.exec (π.pc code 17) (DivPre (fun s => s.RIP = (π.pc code 17)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 6 : Operand 32).read s))) (idivR32Effect (π.pc code 17) 2 6) (Reg.operands [.gpr 6, .gpr 2, .gpr 0] [])) #v[57, 59, 0]
    (.letOp (n := 67) (.exec (π.pc code 18) (ForAllInputs (DataStorePre (π.pc code 18) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 18) 6 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 68) (.out (π.pc code 19) (movR32M32LowEffect (π.pc code 19) 6 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 19) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 19) 6 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x10)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 20) 7 (.sib 12 none 0 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 12] [])) #v[7, 12]
    (.letOp (n := 71) (.exec (π.pc code 21) (ForAllInputs (DataStorePre (π.pc code 21) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 21) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[65, 4]
    (.letOp (n := 72) (.out (π.pc code 22) (movR32R32Effect (π.pc code 22) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[68]
    (.letOp (n := 73) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR32R32Effect (π.pc code 22) 2 0 6) (Reg.operands [.gpr 6] [])) #v[68]
    (.letOp (n := 74) (.out (π.pc code 23) (imulR32R32Effect (π.pc code 23) 4 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 15] []) (.reg (.gpr 0))) #v[72, 62]
    (.letOp (n := 75) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (imulR32R32Effect (π.pc code 23) 4 0 15) (Reg.operands [.gpr 0, .gpr 15] [])) #v[72, 62]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 74), (1, 55), (2, 64), (4, 4), (5, 5), (6, 68), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 12 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[61, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 71) (.out (π.pc code 8) (subR64Imm8Effect (π.pc code 8) 4 0x58) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (subR64Imm8Effect (π.pc code 8) 4 0x58) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 9) (movR32M32LowEffect (π.pc code 9) 0 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 9) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 9) 0 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 75) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 10) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 10) 6 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 71]
    (.letOp (n := 76) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 11) 1 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 71]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 73), (1, 1), (2, 2), (3, 3), (4, 71), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) (.node (b39 π) .nil .nil) .nil)) (.node (b11 π) (.node
    (b19 π) (.node (b35 π) .nil .nil) .nil) (.node (b27 π) .nil .nil))) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π) (.node
    (b41 π) .nil .nil) .nil)) (.node (b13 π) (.node (b21 π) (.node (b37 π) .nil .nil) .nil) (.node
    (b29 π) .nil .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node
    (b32 π) .nil .nil) .nil) (.node (b24 π) (.node (b40 π) .nil .nil) .nil)) (.node (b12 π) (.node
    (b20 π) (.node (b36 π) .nil .nil) .nil) (.node (b28 π) .nil .nil))) (.node (b6 π) (.node
    (b10 π) (.node (b18 π) (.node (b34 π) .nil .nil) .nil) (.node (b26 π) .nil .nil)) (.node
    (b14 π) (.node (b22 π) (.node (b38 π) .nil .nil) .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"memory_map_weights", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x401aa0 : Nat := 0
noncomputable abbrev block_0x401abf : Nat := 1
noncomputable abbrev block_0x401ae5 : Nat := 2
noncomputable abbrev block_0x401b13 : Nat := 3
noncomputable abbrev block_0x401b3b : Nat := 4
noncomputable abbrev block_0x401b56 : Nat := 5
noncomputable abbrev block_0x401b71 : Nat := 6
noncomputable abbrev block_0x401b80 : Nat := 7
noncomputable abbrev block_0x401ba7 : Nat := 8
noncomputable abbrev block_0x401bc7 : Nat := 9
noncomputable abbrev block_0x401bd8 : Nat := 10
noncomputable abbrev block_0x401c00 : Nat := 11
noncomputable abbrev block_0x401c17 : Nat := 12
noncomputable abbrev block_0x401c5c : Nat := 13
noncomputable abbrev block_0x401ca0 : Nat := 14
noncomputable abbrev block_0x401cb7 : Nat := 15
noncomputable abbrev block_0x401ce7 : Nat := 16
noncomputable abbrev block_0x401d20 : Nat := 17
noncomputable abbrev block_0x401d37 : Nat := 18
noncomputable abbrev block_0x401d54 : Nat := 19
noncomputable abbrev block_0x401d80 : Nat := 20
noncomputable abbrev block_0x401d97 : Nat := 21
noncomputable abbrev block_0x401dc2 : Nat := 22
noncomputable abbrev block_0x401e00 : Nat := 23
noncomputable abbrev block_0x401e17 : Nat := 24
noncomputable abbrev block_0x401e37 : Nat := 25
noncomputable abbrev block_0x401e60 : Nat := 26
noncomputable abbrev block_0x401e77 : Nat := 27
noncomputable abbrev block_0x401e8f : Nat := 28
noncomputable abbrev block_0x401ea0 : Nat := 29
noncomputable abbrev block_0x401eb7 : Nat := 30
noncomputable abbrev block_0x401ebd : Nat := 31
noncomputable abbrev block_0x401ec9 : Nat := 32
noncomputable abbrev block_0x401ee8 : Nat := 33
noncomputable abbrev block_0x401ef2 : Nat := 34
noncomputable abbrev block_0x401f08 : Nat := 35
noncomputable abbrev block_0x401f15 : Nat := 36
noncomputable abbrev block_0x401f22 : Nat := 37
noncomputable abbrev block_0x401f2f : Nat := 38
noncomputable abbrev block_0x401f3c : Nat := 39
noncomputable abbrev block_0x401f49 : Nat := 40
noncomputable abbrev block_0x401f56 : Nat := 41

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 42 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 42 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.memory_map_weights
