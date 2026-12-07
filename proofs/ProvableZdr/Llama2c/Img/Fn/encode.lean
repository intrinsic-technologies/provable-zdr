/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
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
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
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

namespace ProvableZdr.Llama2c.Img.Fn.encode

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x83, 0xEC, 0x28, 0x89, 0x4C,
    0x24, 0x0C, 0x48, 0x85, 0xF6, 0x0F, 0x84, 0xAE, 0x03, 0x00, 0x00, 0x48, 0x83, 0x7F, 0x10, 0x00,
    0x49, 0x89, 0xFD, 0x48, 0x89, 0xF3, 0x41, 0x89, 0xD7, 0x4C, 0x89, 0xC5, 0x4D, 0x89, 0xCE, 0x0F,
    0x84, 0x13, 0x03, 0x00, 0x00, 0x41, 0x8B, 0x45, 0x1C, 0x8D, 0x7C, 0x00, 0x03, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x49, 0x89, 0xC4, 0x45, 0x84, 0xFF, 0x0F, 0x85, 0x52, 0x01, 0x00, 0x00, 0x41, 0xC7,
    0x06, 0x00, 0x00, 0x00, 0x00, 0x80, 0x3B, 0x00, 0x0F, 0x85, 0x59, 0x01, 0x00, 0x00, 0x41, 0x8B,
    0x16, 0x83, 0xFA, 0x01, 0x0F, 0x8E, 0x08, 0x01, 0x00, 0x00, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0xF3, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x44, 0x24, 0x04, 0xFF, 0xFF, 0xFF, 0xFF,
    0x45, 0x31, 0xFF, 0xBB, 0xFF, 0xFF, 0xFF, 0xFF, 0xF3, 0x0F, 0x11, 0x54, 0x24, 0x08, 0x66, 0x90,
    0x49, 0x8B, 0x45, 0x00, 0x4A, 0x63, 0x54, 0xBD, 0x04, 0xBE, 0x9B, 0x30, 0x41, 0x00, 0x4C, 0x89,
    0xE7, 0x48, 0x8B, 0x0C, 0xD0, 0x4A, 0x63, 0x54, 0xBD, 0x00, 0x48, 0x8B, 0x14, 0xD0, 0x31, 0xC0,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x75, 0x10, 0x49, 0x63, 0x55, 0x18, 0x41, 0xB8, 0x60,
    0x15, 0x40, 0x00, 0xB9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x7C, 0x24, 0x10, 0x4C, 0x89, 0x64,
    0x24, 0x10, 0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x85, 0xC0, 0x74, 0x34, 0x8B, 0x40, 0x08, 0x83, 0xF8, 0xFF, 0x74, 0x2C, 0x49, 0x8B, 0x55,
    0x08, 0x48, 0x63, 0xC8, 0xF3, 0x0F, 0x10, 0x4C, 0x24, 0x08, 0xF3, 0x0F, 0x10, 0x04, 0x8A, 0x0F,
    0x2F, 0xC1, 0x0F, 0x46, 0x44, 0x24, 0x04, 0xF3, 0x0F, 0x5F, 0xC1, 0x89, 0x44, 0x24, 0x04, 0x41,
    0x0F, 0x47, 0xDF, 0xF3, 0x0F, 0x11, 0x44, 0x24, 0x08, 0x41, 0x8B, 0x16, 0x49, 0x83, 0xC7, 0x01,
    0x8D, 0x42, 0xFF, 0x44, 0x39, 0xF8, 0x0F, 0x8F, 0x64, 0xFF, 0xFF, 0xFF, 0x83, 0xFB, 0xFF, 0x74,
    0x41, 0x8B, 0x7C, 0x24, 0x04, 0x48, 0x63, 0xC3, 0x89, 0x7C, 0x85, 0x00, 0x8D, 0x43, 0x01, 0x41,
    0x8B, 0x1E, 0x8D, 0x53, 0xFF, 0x39, 0xD0, 0x7D, 0x1D, 0x48, 0x98, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x8B, 0x54, 0x85, 0x04, 0x89, 0x54, 0x85, 0x00, 0x41, 0x8B, 0x1E, 0x48, 0x83, 0xC0, 0x01, 0x8D,
    0x53, 0xFF, 0x39, 0xC2, 0x7F, 0xEA, 0x41, 0x89, 0x16, 0x83, 0xFA, 0x01, 0x0F, 0x8F, 0xFE, 0xFE,
    0xFF, 0xFF, 0x80, 0x7C, 0x24, 0x0C, 0x00, 0x74, 0x11, 0x8D, 0x42, 0x01, 0x48, 0x63, 0xD2, 0x41,
    0x89, 0x06, 0xC7, 0x44, 0x95, 0x00, 0x02, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x28, 0x4C, 0x89,
    0xE7, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xE9, 0x00, 0x00, 0x00, 0x00,
    0x41, 0xC7, 0x06, 0x01, 0x00, 0x00, 0x00, 0xC7, 0x45, 0x00, 0x01, 0x00, 0x00, 0x00, 0x80, 0x3B,
    0x00, 0x0F, 0x84, 0xA7, 0xFE, 0xFF, 0xFF, 0x49, 0x8B, 0x75, 0x10, 0x49, 0x63, 0x55, 0x18, 0x41,
    0xB8, 0x60, 0x15, 0x40, 0x00, 0xB9, 0x10, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x44, 0x24, 0x18, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x8D, 0x7C, 0x24, 0x10, 0x48, 0xC7, 0x44, 0x24, 0x10, 0xC5, 0x30, 0x41,
    0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x0F, 0x84, 0xD0, 0x01, 0x00, 0x00, 0x8B,
    0x48, 0x08, 0x49, 0x63, 0x06, 0x8D, 0x50, 0x01, 0x41, 0x89, 0x16, 0x89, 0x4C, 0x85, 0x00, 0x0F,
    0xB6, 0x03, 0x84, 0xC0, 0x75, 0x66, 0xE9, 0x53, 0xFE, 0xFF, 0xFF, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x49, 0x63, 0x55, 0x18, 0x49, 0x8B, 0x75, 0x10, 0xB9, 0x10, 0x00, 0x00, 0x00, 0x41, 0xB8, 0x60,
    0x15, 0x40, 0x00, 0x48, 0x8D, 0x7C, 0x24, 0x10, 0x4C, 0x89, 0x64, 0x24, 0x10, 0x48, 0xC7, 0x44,
    0x24, 0x18, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x63, 0x16, 0x8D, 0x4A,
    0x01, 0x48, 0x8D, 0x54, 0x95, 0x00, 0x48, 0x85, 0xC0, 0x0F, 0x84, 0x81, 0x00, 0x00, 0x00, 0x8B,
    0x40, 0x08, 0x83, 0xF8, 0xFF, 0x74, 0x79, 0x41, 0x89, 0x0E, 0x89, 0x02, 0x0F, 0xB6, 0x43, 0x01,
    0x48, 0x83, 0xC3, 0x01, 0x84, 0xC0, 0x0F, 0x84, 0xF2, 0xFD, 0xFF, 0xFF, 0x89, 0xC2, 0x81, 0xE2,
    0xC0, 0x00, 0x00, 0x00, 0x81, 0xFA, 0x80, 0x00, 0x00, 0x00, 0x0F, 0x84, 0xC0, 0x00, 0x00, 0x00,
    0x4C, 0x89, 0xE2, 0xB9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xBF, 0x01, 0x00, 0x00, 0x00, 0x88, 0x02,
    0x0F, 0xB6, 0x43, 0x01, 0x43, 0xC6, 0x04, 0x3C, 0x00, 0x89, 0xC2, 0x81, 0xE2, 0xC0, 0x00, 0x00,
    0x00, 0x81, 0xFA, 0x80, 0x00, 0x00, 0x00, 0x0F, 0x85, 0x63, 0xFF, 0xFF, 0xFF, 0x84, 0xC9, 0x0F,
    0x84, 0x5B, 0xFF, 0xFF, 0xFF, 0x48, 0x83, 0xC3, 0x01, 0x4B, 0x8D, 0x14, 0x3C, 0x49, 0x83, 0xC7,
    0x01, 0x49, 0x83, 0xFF, 0x04, 0x0F, 0x95, 0xC1, 0xEB, 0xC4, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x41, 0x0F, 0xB6, 0x04, 0x24, 0x41, 0x89, 0x0E, 0x83, 0xC0, 0x03, 0x89, 0x02, 0x49, 0x83, 0xFF,
    0x01, 0x74, 0x4E, 0x49, 0x63, 0x06, 0x41, 0x0F, 0xB6, 0x54, 0x24, 0x01, 0x8D, 0x48, 0x01, 0x83,
    0xC2, 0x03, 0x41, 0x89, 0x0E, 0x89, 0x54, 0x85, 0x00, 0x49, 0x83, 0xFF, 0x02, 0x74, 0x32, 0x49,
    0x63, 0x06, 0x41, 0x0F, 0xB6, 0x54, 0x24, 0x02, 0x8D, 0x48, 0x01, 0x83, 0xC2, 0x03, 0x41, 0x89,
    0x0E, 0x89, 0x54, 0x85, 0x00, 0x49, 0x83, 0xFF, 0x04, 0x75, 0x16, 0x49, 0x63, 0x06, 0x41, 0x0F,
    0xB6, 0x54, 0x24, 0x03, 0x8D, 0x48, 0x01, 0x83, 0xC2, 0x03, 0x41, 0x89, 0x0E, 0x89, 0x54, 0x85,
    0x00, 0x0F, 0xB6, 0x43, 0x01, 0xE9, 0x26, 0xFF, 0xFF, 0xFF, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x45, 0x31, 0xFF, 0xE9, 0x71, 0xFF, 0xFF, 0xFF, 0x4C, 0x63, 0x67, 0x18, 0x4C, 0x89, 0xE7, 0x44,
    0x89, 0x64, 0x24, 0x04, 0x48, 0xC1, 0xE7, 0x04, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x54, 0x24,
    0x04, 0x49, 0x89, 0x45, 0x10, 0x48, 0x89, 0xC7, 0x85, 0xD2, 0x7E, 0x3C, 0x49, 0x8B, 0x75, 0x00,
    0x48, 0x89, 0xC2, 0x31, 0xC0, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x48, 0x8B, 0x0C, 0xC6, 0x89, 0x42, 0x08, 0x48, 0x83, 0xC0, 0x01, 0x48, 0x83, 0xC2, 0x10, 0x48,
    0x89, 0x4A, 0xF0, 0x49, 0x39, 0xC4, 0x75, 0xE8, 0xB9, 0x60, 0x15, 0x40, 0x00, 0xBA, 0x10, 0x00,
    0x00, 0x00, 0x4C, 0x89, 0xE6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x76, 0xFC, 0xFF, 0xFF, 0xB9,
    0xFF, 0xFF, 0xFF, 0xFF, 0xE9, 0x29, 0xFE, 0xFF, 0xFF, 0xBF, 0x82, 0x30, 0x41, 0x00, 0xBA, 0x18,
    0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x90]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 2), (0x8, 1), (0x9, 1), (0xa, 4), (0xe, 4),
    (0x12, 3), (0x15, 6), (0x1b, 5), (0x20, 3), (0x23, 3), (0x26, 3), (0x29, 3), (0x2c, 3),
    (0x2f, 6), (0x35, 4), (0x39, 4), (0x3d, 5), (0x42, 3), (0x45, 3), (0x48, 6), (0x4e, 7),
    (0x55, 3), (0x58, 6), (0x5e, 3), (0x61, 3), (0x64, 6), (0x6a, 6), (0x70, 8), (0x78, 8),
    (0x80, 3), (0x83, 5), (0x88, 6), (0x8e, 2), (0x90, 4), (0x94, 5), (0x99, 5), (0x9e, 3),
    (0xa1, 4), (0xa5, 5), (0xaa, 4), (0xae, 2), (0xb0, 5), (0xb5, 4), (0xb9, 4), (0xbd, 6),
    (0xc3, 5), (0xc8, 5), (0xcd, 5), (0xd2, 9), (0xdb, 5), (0xe0, 3), (0xe3, 2), (0xe5, 3),
    (0xe8, 3), (0xeb, 2), (0xed, 4), (0xf1, 3), (0xf4, 6), (0xfa, 5), (0xff, 3), (0x102, 5),
    (0x107, 4), (0x10b, 4), (0x10f, 4), (0x113, 6), (0x119, 3), (0x11c, 4), (0x120, 3), (0x123, 3),
    (0x126, 6), (0x12c, 3), (0x12f, 2), (0x131, 4), (0x135, 3), (0x138, 4), (0x13c, 3), (0x13f, 3),
    (0x142, 3), (0x145, 2), (0x147, 2), (0x149, 2), (0x14b, 5), (0x150, 4), (0x154, 4), (0x158, 3),
    (0x15b, 4), (0x15f, 3), (0x162, 2), (0x164, 2), (0x166, 3), (0x169, 3), (0x16c, 6), (0x172, 5),
    (0x177, 2), (0x179, 3), (0x17c, 3), (0x17f, 3), (0x182, 8), (0x18a, 4), (0x18e, 3), (0x191, 1),
    (0x192, 1), (0x193, 2), (0x195, 2), (0x197, 2), (0x199, 2), (0x19b, 5), (0x1a0, 7), (0x1a7, 7),
    (0x1ae, 3), (0x1b1, 6), (0x1b7, 4), (0x1bb, 4), (0x1bf, 6), (0x1c5, 5), (0x1ca, 9), (0x1d3, 5),
    (0x1d8, 9), (0x1e1, 5), (0x1e6, 3), (0x1e9, 6), (0x1ef, 3), (0x1f2, 3), (0x1f5, 3), (0x1f8, 3),
    (0x1fb, 4), (0x1ff, 3), (0x202, 2), (0x204, 2), (0x206, 5), (0x210, 4), (0x214, 4), (0x218, 5),
    (0x21d, 6), (0x223, 5), (0x228, 5), (0x22d, 9), (0x236, 5), (0x23b, 3), (0x23e, 3), (0x241, 5),
    (0x246, 3), (0x249, 6), (0x24f, 3), (0x252, 3), (0x255, 2), (0x257, 3), (0x25a, 2), (0x25c, 4),
    (0x260, 4), (0x264, 2), (0x266, 6), (0x26c, 2), (0x26e, 6), (0x274, 6), (0x27a, 6), (0x280, 3),
    (0x283, 5), (0x288, 6), (0x28e, 2), (0x290, 4), (0x294, 5), (0x299, 2), (0x29b, 6), (0x2a1, 6),
    (0x2a7, 6), (0x2ad, 2), (0x2af, 6), (0x2b5, 4), (0x2b9, 4), (0x2bd, 4), (0x2c1, 4), (0x2c5, 3),
    (0x2c8, 2), (0x2d0, 5), (0x2d5, 3), (0x2d8, 3), (0x2db, 2), (0x2dd, 4), (0x2e1, 2), (0x2e3, 3),
    (0x2e6, 6), (0x2ec, 3), (0x2ef, 3), (0x2f2, 3), (0x2f5, 4), (0x2f9, 4), (0x2fd, 2), (0x2ff, 3),
    (0x302, 6), (0x308, 3), (0x30b, 3), (0x30e, 3), (0x311, 4), (0x315, 4), (0x319, 2), (0x31b, 3),
    (0x31e, 6), (0x324, 3), (0x327, 3), (0x32a, 3), (0x32d, 4), (0x331, 4), (0x335, 5), (0x340, 3),
    (0x343, 5), (0x348, 4), (0x34c, 3), (0x34f, 5), (0x354, 4), (0x358, 5), (0x35d, 4), (0x361, 4),
    (0x365, 3), (0x368, 2), (0x36a, 2), (0x36c, 4), (0x370, 3), (0x373, 2), (0x375, 11),
    (0x380, 11), (0x38b, 5), (0x390, 4), (0x394, 3), (0x397, 4), (0x39b, 4), (0x39f, 4), (0x3a3, 3),
    (0x3a6, 2), (0x3a8, 5), (0x3ad, 5), (0x3b2, 3), (0x3b5, 5), (0x3ba, 5), (0x3bf, 5), (0x3c4, 5),
    (0x3c9, 5), (0x3ce, 5), (0x3d3, 5), (0x3d8, 7), (0x3df, 5), (0x3e4, 5), (0x3e9, 5), (0x3ee, 2)]
  relocs := [⟨0x3e, .plt32, "malloc", (-4)⟩, ⟨0x74, .pc32, ".rodata", 1864⟩,
    ⟨0xb1, .plt32, "sprintf", (-4)⟩, ⟨0xdc, .plt32, "bsearch", (-4)⟩, ⟨0x19c, .plt32, "free", (-4)⟩,
    ⟨0x1e2, .plt32, "bsearch", (-4)⟩, ⟨0x237, .plt32, "bsearch", (-4)⟩,
    ⟨0x359, .plt32, "malloc", (-4)⟩, ⟨0x3b6, .plt32, "qsort", (-4)⟩, ⟨0x3db, .pc32, "stderr", (-4)⟩,
    ⟨0x3e0, .plt32, "fwrite", (-4)⟩, ⟨0x3ea, .plt32, "exit", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xe (.node 0x2c (.node 0x78 (.node 0x102
    (.node 0x1f8 .nil .nil) (.node 0x2ff .nil .nil)) (.node 0x172 (.node 0x280 .nil .nil)
    (.node 0x380 .nil .nil))) (.node 0xbd (.node 0x13f (.node 0x241 .nil .nil)
    (.node 0x340 .nil .nil)) (.node 0x1a7 (.node 0x2c5 .nil .nil) (.node 0x3c9 .nil .nil))))
    (.node 0x4e (.node 0x9e (.node 0x123 (.node 0x218 .nil .nil) (.node 0x31b .nil .nil))
    (.node 0x191 (.node 0x2a1 .nil .nil) (.node 0x3a6 .nil .nil))) (.node 0xe5 (.node 0x158
    (.node 0x25c .nil .nil) (.node 0x361 .nil .nil)) (.node 0x1d3 (.node 0x2e3 .nil .nil) .nil))))
    (.node 0x20 (.node 0x3d (.node 0x8e (.node 0x113 (.node 0x204 .nil .nil)
    (.node 0x30e .nil .nil)) (.node 0x17f (.node 0x290 .nil .nil) (.node 0x397 .nil .nil)))
    (.node 0xd2 (.node 0x149 (.node 0x252 .nil .nil) (.node 0x34f .nil .nil)) (.node 0x1bb
    (.node 0x2d8 .nil .nil) (.node 0x3df .nil .nil)))) (.node 0x61 (.node 0xae (.node 0x131
    (.node 0x22d .nil .nil) (.node 0x32a .nil .nil)) (.node 0x197 (.node 0x2b5 .nil .nil)
    (.node 0x3b5 .nil .nil))) (.node 0xf1 (.node 0x164 (.node 0x26c .nil .nil)
    (.node 0x36c .nil .nil)) (.node 0x1e9 (.node 0x2f2 .nil .nil) .nil))))) (.node 0x9 (.node 0x15
    (.node 0x35 (.node 0x83 (.node 0x10b (.node 0x1ff .nil .nil) (.node 0x308 .nil .nil))
    (.node 0x179 (.node 0x288 .nil .nil) (.node 0x390 .nil .nil))) (.node 0xc8 (.node 0x145
    (.node 0x249 .nil .nil) (.node 0x348 .nil .nil)) (.node 0x1b1 (.node 0x2d0 .nil .nil)
    (.node 0x3d3 .nil .nil)))) (.node 0x58 (.node 0xa5 (.node 0x12c (.node 0x223 .nil .nil)
    (.node 0x324 .nil .nil)) (.node 0x193 (.node 0x2ad .nil .nil) (.node 0x3ad .nil .nil)))
    (.node 0xeb (.node 0x15f (.node 0x264 .nil .nil) (.node 0x368 .nil .nil)) (.node 0x1e1
    (.node 0x2ec .nil .nil) .nil)))) (.node 0x26 (.node 0x45 (.node 0x94 (.node 0x11c
    (.node 0x210 .nil .nil) (.node 0x315 .nil .nil)) (.node 0x18a (.node 0x299 .nil .nil)
    (.node 0x39f .nil .nil))) (.node 0xe0 (.node 0x150 (.node 0x257 .nil .nil)
    (.node 0x358 .nil .nil)) (.node 0x1c5 (.node 0x2dd .nil .nil) (.node 0x3e9 .nil .nil))))
    (.node 0x6a (.node 0xb5 (.node 0x138 (.node 0x23b .nil .nil) (.node 0x331 .nil .nil))
    (.node 0x19b (.node 0x2bd .nil .nil) (.node 0x3bf .nil .nil))) (.node 0xfa (.node 0x169
    (.node 0x274 .nil .nil) (.node 0x373 .nil .nil)) (.node 0x1f2
    (.node 0x2f9 .nil .nil) .nil)))))) (.node 0x4 (.node 0x8 (.node 0x12 (.node 0x2f (.node 0x80
    (.node 0x107 (.node 0x1fb .nil .nil) (.node 0x302 .nil .nil)) (.node 0x177
    (.node 0x283 .nil .nil) (.node 0x38b .nil .nil))) (.node 0xc3 (.node 0x142
    (.node 0x246 .nil .nil) (.node 0x343 .nil .nil)) (.node 0x1ae (.node 0x2c8 .nil .nil)
    (.node 0x3ce .nil .nil)))) (.node 0x55 (.node 0xa1 (.node 0x126 (.node 0x21d .nil .nil)
    (.node 0x31e .nil .nil)) (.node 0x192 (.node 0x2a7 .nil .nil) (.node 0x3a8 .nil .nil)))
    (.node 0xe8 (.node 0x15b (.node 0x260 .nil .nil) (.node 0x365 .nil .nil)) (.node 0x1d8
    (.node 0x2e6 .nil .nil) .nil)))) (.node 0x23 (.node 0x42 (.node 0x90 (.node 0x119
    (.node 0x206 .nil .nil) (.node 0x311 .nil .nil)) (.node 0x182 (.node 0x294 .nil .nil)
    (.node 0x39b .nil .nil))) (.node 0xdb (.node 0x14b (.node 0x255 .nil .nil)
    (.node 0x354 .nil .nil)) (.node 0x1bf (.node 0x2db .nil .nil) (.node 0x3e4 .nil .nil))))
    (.node 0x64 (.node 0xb0 (.node 0x135 (.node 0x236 .nil .nil) (.node 0x32d .nil .nil))
    (.node 0x199 (.node 0x2b9 .nil .nil) (.node 0x3ba .nil .nil))) (.node 0xf4 (.node 0x166
    (.node 0x26e .nil .nil) (.node 0x370 .nil .nil)) (.node 0x1ef
    (.node 0x2f5 .nil .nil) .nil))))) (.node 0xa (.node 0x1b (.node 0x39 (.node 0x88 (.node 0x10f
    (.node 0x202 .nil .nil) (.node 0x30b .nil .nil)) (.node 0x17c (.node 0x28e .nil .nil)
    (.node 0x394 .nil .nil))) (.node 0xcd (.node 0x147 (.node 0x24f .nil .nil)
    (.node 0x34c .nil .nil)) (.node 0x1b7 (.node 0x2d5 .nil .nil) (.node 0x3d8 .nil .nil))))
    (.node 0x5e (.node 0xaa (.node 0x12f (.node 0x228 .nil .nil) (.node 0x327 .nil .nil))
    (.node 0x195 (.node 0x2af .nil .nil) (.node 0x3b2 .nil .nil))) (.node 0xed (.node 0x162
    (.node 0x266 .nil .nil) (.node 0x36a .nil .nil)) (.node 0x1e6 (.node 0x2ef .nil .nil) .nil))))
    (.node 0x29 (.node 0x48 (.node 0x99 (.node 0x120 (.node 0x214 .nil .nil)
    (.node 0x319 .nil .nil)) (.node 0x18e (.node 0x29b .nil .nil) (.node 0x3a3 .nil .nil)))
    (.node 0xe3 (.node 0x154 (.node 0x25a .nil .nil) (.node 0x35d .nil .nil)) (.node 0x1ca
    (.node 0x2e1 .nil .nil) (.node 0x3ee .nil .nil)))) (.node 0x70 (.node 0xb9 (.node 0x13c
    (.node 0x23e .nil .nil) (.node 0x335 .nil .nil)) (.node 0x1a0 (.node 0x2c1 .nil .nil)
    (.node 0x3c4 .nil .nil))) (.node 0xff (.node 0x16c (.node 0x27a .nil .nil)
    (.node 0x375 .nil .nil)) (.node 0x1f5 (.node 0x2fd .nil .nil) .nil)))))))
  firsts := (.node 0x0 (.node 0xa (.node 0x14 (.node 0x1e (.node 0x4b (.node 0x95 .nil .nil)
    (.node 0xdb .nil .nil)) (.node 0x72 (.node 0xb1 .nil .nil) .nil)) (.node 0x37 (.node 0x5f
    (.node 0xa2 .nil .nil) (.node 0xed .nil .nil)) (.node 0x84 (.node 0xcd .nil .nil) .nil)))
    (.node 0x1a (.node 0x2d (.node 0x55 (.node 0x9b .nil .nil) (.node 0xe8 .nil .nil)) (.node 0x7c
    (.node 0xbf .nil .nil) .nil)) (.node 0x44 (.node 0x65 (.node 0xab .nil .nil)
    (.node 0xf4 .nil .nil)) (.node 0x8d (.node 0xd1 .nil .nil) .nil)))) (.node 0x11 (.node 0x17
    (.node 0x24 (.node 0x53 (.node 0x98 .nil .nil) (.node 0xe1 .nil .nil)) (.node 0x7a
    (.node 0xb7 .nil .nil) .nil)) (.node 0x3a (.node 0x61 (.node 0xa9 .nil .nil)
    (.node 0xef .nil .nil)) (.node 0x85 (.node 0xcf .nil .nil) .nil))) (.node 0x1d (.node 0x35
    (.node 0x5c (.node 0x9f .nil .nil) (.node 0xec .nil .nil)) (.node 0x7d
    (.node 0xc7 .nil .nil) .nil)) (.node 0x49 (.node 0x6e (.node 0xac .nil .nil)
    (.node 0xf6 .nil .nil)) (.node 0x92 (.node 0xd6 .nil .nil) .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 1, 2, 1] (.node [2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 1]
    (.node [2, 1, 2, 2, 1, 1] (.node [2, 2, 1, 2, 2, 2, 3, 1] (.node [1, 1, 2] .nil .nil)
    (.node [2, 2, 2, 1, 1, 1] .nil .nil)) (.node [2, 2, 2, 2, 1, 2, 1, 3]
    (.node [2, 1, 2, 1, 2, 1] .nil .nil) .nil)) (.node [2, 2, 1] (.node [2, 1]
    (.node [1, 2, 1, 2, 2, 2, 1] .nil .nil) (.node [2, 0] .nil .nil)) (.node [0]
    (.node [2, 0] .nil .nil) .nil))) (.node [2, 4, 1] (.node [2, 2, 2, 2, 2, 1, 1, 3]
    (.node [2, 1, 2, 2, 2, 4, 1] (.node [2, 2, 2, 1] .nil .nil) (.node [2, 2, 2, 3] .nil .nil))
    (.node [2] (.node [2, 2, 2, 2, 1, 1, 2, 1] .nil .nil) .nil)) (.node [2, 2, 2, 4, 1]
    (.node [2, 2, 3, 3, 3, 3, 3, 3, 0] (.node [2] .nil .nil) (.node [2, 3] .nil .nil))
    (.node [2, 2, 2, 2, 1] (.node [2, 2, 1, 2, 3] .nil .nil) .nil)))) (.node [2, 2, 3]
    (.node [1, 2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 1] .nil .nil)
    (.node [2, 1, 2, 2, 1, 2, 1] .nil .nil)) (.node [2, 1]
    (.node [2, 2, 2, 2, 1, 1, 2, 1] .nil .nil) .nil)) (.node [2, 2, 2, 2, 4, 2, 3, 1, 2, 1]
    (.node [2, 2, 1, 1] (.node [2, 1] .nil .nil) (.node [2, 2, 2, 2, 3] .nil .nil))
    (.node [2, 2, 2, 2, 2, 1, 1, 3] (.node [2, 0] .nil .nil) .nil))) (.node [1] (.node [2, 1]
    (.node [1, 4, 1] (.node [2, 2, 2] .nil .nil) (.node [0] .nil .nil))
    (.node [2, 2, 1, 1, 2, 2, 1] (.node [2, 2, 2, 2, 1, 1] .nil .nil) .nil)) (.node [2, 1]
    (.node [1, 1, 2, 1] (.node [2, 2, 2, 2, 0] .nil .nil) (.node [1] .nil .nil)) (.node [2, 2, 1]
    (.node [2, 1, 2, 4, 1] .nil .nil) .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc01fd7 (.node 0x6dff81ffc0ef7b (.node 0x6dff81fdc07f30
    (.node 0x6dff81ffc07f7a (.node 0x6dff81ffc07f7f .nil .nil) (.node 0x6dff81ffc0ffb9 .nil .nil))
    (.node 0x6dff81ffc0fe39 (.node 0x6dff81ffc0ff7e .nil .nil) .nil)) (.node 0x6dff81ffc0ff7b
    (.node 0x6dff81ffc05f77 (.node 0x6dff81ffc0fe3f .nil .nil) (.node 0x6dff81ffc07f78 .nil .nil))
    (.node 0x6dff81ffc07f73 (.node 0x6dff81ffc07f7a .nil .nil) .nil))) (.node 0x6dff81ffc07f73
    (.node 0x6dff81ffc0fe39 (.node 0x6dff81ffc07f73 (.node 0x6dff81ffc07e3b .nil .nil)
    (.node 0x6dff81ffc0ffb9 .nil .nil)) (.node 0x6dff81ffc07f79
    (.node 0x6dff81ffc0ff78 .nil .nil) .nil)) (.node 0x6dff81ffc0ff7a (.node 0x6dff81ffc01f57
    (.node 0x6dff81ffc0fe3b .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff79
    (.node 0x6dff81ffc0efff .nil .nil) .nil)))) (.node 0x6dff81ffc0ff7e (.node 0x6dff81ffc0ff7b
    (.node 0x6dff81ffc0ff38 (.node 0x6dff81ffc07f73 (.node 0x6dff81ffc07f7b .nil .nil)
    (.node 0x6dff81ffc0fffd .nil .nil)) (.node 0x6dff81ffc07f79
    (.node 0x6dff81ffc0ff78 .nil .nil) .nil)) (.node 0x6dff81fe40ff79 (.node 0x6dff81ffc05f76
    (.node 0x6dff81ffc0fe3b .nil .nil) (.node 0x6dff81ffc0ff39 .nil .nil)) (.node 0x6dff81ffc0fe39
    (.node 0x6dff81ffc07e3b .nil .nil) .nil))) (.node 0x6dff81fdc07f30 (.node 0x6dff81ffc0ff7b
    (.node 0x6dff81ffc07f77 (.node 0x6dff81ffc07e39 .nil .nil) (.node 0x6dff81ffc0ff7e .nil .nil))
    (.node 0x6dff81ffc07f7a (.node 0x6dff81ffc07f78 .nil .nil) .nil)) (.node 0x6dff81ffc07f7f
    (.node 0x6dff81ffc0ff7b (.node 0x6dff81ffc0fe3b .nil .nil) (.node 0x0 .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff39 .nil .nil) .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 246)

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 244) (movR32Imm32Effect (π.pc code 244) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 244) (fun s => s.RIP = (π.pc code 244)) (movR32Imm32Effect (π.pc code 244) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 245) (callEffect (fun _ => (π.sym "exit")) (π.pc code 246)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 245) (ForAllInputs (DataPushPre (π.pc code 245))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 246)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 246⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 54, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 239) (movR32Imm32Effect (π.pc code 239) 5 7 0x413082) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (movR32Imm32Effect (π.pc code 239) 5 7 0x413082) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 240) (movR32Imm32Effect (π.pc code 240) 5 2 0x18) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (movR32Imm32Effect (π.pc code 240) 5 2 0x18) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 241) (movR32Imm32Effect (π.pc code 241) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (movR32Imm32Effect (π.pc code 241) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 242) (movR64M64Effect (π.pc code 242) 1 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 242) (ForAllInputs (DataLoadPre (π.pc code 242) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 242) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 242) 1 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 243) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 244)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 243) (ForAllInputs (DataPushPre (π.pc code 243))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 244)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 244⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 61), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 53, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 237) (movR32Imm32Effect (π.pc code 237) 5 1 0xffffffff) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (movR32Imm32Effect (π.pc code 237) 5 1 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 26, RegMap.args [(1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b50 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 2, RegMap.args (entryMap (live 50)) 55⟩)

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 232) (movR32Imm32Effect (π.pc code 232) 5 1 0x401560) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 232) (fun s => s.RIP = (π.pc code 232)) (movR32Imm32Effect (π.pc code 232) 5 1 0x401560) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 233) (movR32Imm32Effect (π.pc code 233) 5 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 233) (fun s => s.RIP = (π.pc code 233)) (movR32Imm32Effect (π.pc code 233) 5 2 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 234) (movR64R64Effect (π.pc code 234) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 60) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (movR64R64Effect (π.pc code 234) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 61) (.out (π.pc code 235) (callEffect (fun _ => (π.sym "qsort")) (π.pc code 236)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 235) (ForAllInputs (DataPushPre (π.pc code 235))) (callEffect (fun _ => (π.sym "qsort")) (π.pc code 236)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 236⟩) #v[]
    (.terminate (.call ⟨.fn "qsort", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 61), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 50, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 225) (movR64M64Effect (π.pc code 225) 1 (.sib 6 (some 0) 3 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 0] []) (.reg (.gpr 1))) #v[6, 0]
    (.letOp (n := 56) (.exec (π.pc code 225) (ForAllInputs (DataLoadPre (π.pc code 225) (fun s => AddrMode.addr (.sib 6 (some 0) 3 .none) s ((π.pc code 225) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 225) 1 (.sib 6 (some 0) 3 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 0]
    (.letOp (n := 57) (.exec (π.pc code 226) (ForAllInputs (DataStorePre (π.pc code 226) (fun s => AddrMode.addr (.base 2 (.d8 0x8)) s ((π.pc code 226) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 226) 0 (.base 2 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 58) (.out (π.pc code 227) (addR64Imm8Effect (π.pc code 227) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 227) (fun s => s.RIP = (π.pc code 227)) (addR64Imm8Effect (π.pc code 227) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.out (π.pc code 228) (addR64Imm8Effect (π.pc code 228) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 61) (.exec (π.pc code 228) (fun s => s.RIP = (π.pc code 228)) (addR64Imm8Effect (π.pc code 228) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 229) (ForAllInputs (DataStorePre (π.pc code 229) (fun s => AddrMode.addr (.base 2 (.d8 0xf0)) s ((π.pc code 229) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 229) 1 (.base 2 (.d8 0xf0))) (Reg.operands [.gpr 1, .gpr 2] [])) #v[55, 60]
    (.letOp (n := 63) (.out (π.pc code 230) (cmpR64R64Effect (π.pc code 230) 12 0) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 0] []) (.flag .ZF)) #v[12, 58]
    (.letOp (n := 64) (.exec (π.pc code 230) (fun s => s.RIP = (π.pc code 230)) (cmpR64R64Effect (π.pc code 230) 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 58]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 48, RegMap.args [(0, 58), (1, 55), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 49, RegMap.args [(0, 58), (1, 55), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 219) (movR64M64Effect (π.pc code 219) 6 (.base 13 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 13] []) (.reg (.gpr 6))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 219) (ForAllInputs (DataLoadPre (π.pc code 219) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 219) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 219) 6 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 220) (movR64R64Effect (π.pc code 220) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 220) (fun s => s.RIP = (π.pc code 220)) (movR64R64Effect (π.pc code 220) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 221) (xorR32R32Effect (π.pc code 221) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (xorR32R32Effect (π.pc code 221) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 222) (fun s => s.RIP = (π.pc code 222)) (fun _ => nopEffect (π.pc code 222) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.exec (π.pc code 223) (fun s => s.RIP = (π.pc code 223)) (fun _ => nopEffect (π.pc code 223) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 224) (fun s => s.RIP = (π.pc code 224)) (fun _ => nopEffect (π.pc code 224) 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 48, RegMap.args [(0, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 214) (movR32M32LowEffect (π.pc code 214) 2 (.sib 4 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 214) (ForAllInputs (DataLoadPre (π.pc code 214) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 214) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 214) 2 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 215) (ForAllInputs (DataStorePre (π.pc code 215) (fun s => AddrMode.addr (.base 13 (.d8 0x10)) s ((π.pc code 215) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 215) 0 (.base 13 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[0, 13]
    (.letOp (n := 58) (.out (π.pc code 216) (movR64R64Effect (π.pc code 216) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (movR64R64Effect (π.pc code 216) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.out (π.pc code 217) (testR32R32Effect (π.pc code 217) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 61) (.out (π.pc code 217) (testR32R32Effect (π.pc code 217) 2 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 62) (.out (π.pc code 217) (testR32R32Effect (π.pc code 217) 2 2 2) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 2] []) (.flag .OF)) #v[55, 55]
    (.letOp (n := 63) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (testR32R32Effect (π.pc code 217) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 64) (.pure (condOp 14)) #v[60, 61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 49, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (20, 61), (21, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 47, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (20, 61), (21, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 209) (movsxdR64M32Effect (π.pc code 209) 4 12 (.base 7 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 209) (ForAllInputs (DataLoadPre (π.pc code 209) (fun s => AddrMode.addr (.base 7 (.d8 0x18)) s ((π.pc code 209) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 209) 4 12 (.base 7 (.d8 0x18))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 210) (movR64R64Effect (π.pc code 210) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (movR64R64Effect (π.pc code 210) 7 12) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 211) (ForAllInputs (DataStorePre (π.pc code 211) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 211) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 211) 12 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 12, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 60) (.out (π.pc code 212) (shlR64Effect (π.pc code 212) 4 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (shlR64Effect (π.pc code 212) 4 7 4) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 62) (.out (π.pc code 213) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 214)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 213) (ForAllInputs (DataPushPre (π.pc code 213))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 214)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 214⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 46, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 207) (xorR32R32Effect (π.pc code 207) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (xorR32R32Effect (π.pc code 207) 3 15 15) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 205) (movzxR32M8Effect (π.pc code 205) 4 0 (.base 3 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 205) (ForAllInputs (DataLoadPre (π.pc code 205) (fun s => AddrMode.addr (.base 3 (.d8 0x1)) s ((π.pc code 205) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 205) 4 0 (.base 3 (.d8 0x1))) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 199) (movsxdR64M32Effect (π.pc code 199) 3 0 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 199) (ForAllInputs (DataLoadPre (π.pc code 199) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 199) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (π.pc code 199) 3 0 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 200) (movzxR32M8Effect (π.pc code 200) 6 2 (.sib 12 none 0 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 200) (ForAllInputs (DataLoadPre (π.pc code 200) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x3)) s ((π.pc code 200) + BitVec.ofNat 64 6)) 1)) (movzxR32M8Effect (π.pc code 200) 6 2 (.sib 12 none 0 (.d8 0x3))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 201) (leaR32Effect (π.pc code 201) 3 1 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (leaR32Effect (π.pc code 201) 3 1 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 202) (addR32Imm8Effect (π.pc code 202) 3 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (addR32Imm8Effect (π.pc code 202) 3 2 0x3) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 203) (ForAllInputs (DataStorePre (π.pc code 203) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 203) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 203) 1 (.base 14 .none)) (Reg.operands [.gpr 1, .gpr 14] [])) #v[59, 14]
    (.letOp (n := 64) (.exec (π.pc code 204) (ForAllInputs (DataStorePre (π.pc code 204) (fun s => AddrMode.addr (.sib 5 (some 0) 2 (.d8 0x0)) s ((π.pc code 204) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 204) 2 (.sib 5 (some 0) 2 (.d8 0x0))) (Reg.operands [.gpr 2, .gpr 5, .gpr 0] [])) #v[61, 5, 55]
    (.terminate (.br ⟨.local 43, RegMap.args [(0, 55), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 191) (movsxdR64M32Effect (π.pc code 191) 3 0 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 191) (ForAllInputs (DataLoadPre (π.pc code 191) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 191) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (π.pc code 191) 3 0 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 192) (movzxR32M8Effect (π.pc code 192) 6 2 (.sib 12 none 0 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 192) (ForAllInputs (DataLoadPre (π.pc code 192) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x2)) s ((π.pc code 192) + BitVec.ofNat 64 6)) 1)) (movzxR32M8Effect (π.pc code 192) 6 2 (.sib 12 none 0 (.d8 0x2))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 193) (leaR32Effect (π.pc code 193) 3 1 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (leaR32Effect (π.pc code 193) 3 1 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 194) (addR32Imm8Effect (π.pc code 194) 3 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 194) (fun s => s.RIP = (π.pc code 194)) (addR32Imm8Effect (π.pc code 194) 3 2 0x3) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 195) (ForAllInputs (DataStorePre (π.pc code 195) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 195) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 195) 1 (.base 14 .none)) (Reg.operands [.gpr 1, .gpr 14] [])) #v[59, 14]
    (.letOp (n := 64) (.exec (π.pc code 196) (ForAllInputs (DataStorePre (π.pc code 196) (fun s => AddrMode.addr (.sib 5 (some 0) 2 (.d8 0x0)) s ((π.pc code 196) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 196) 2 (.sib 5 (some 0) 2 (.d8 0x0))) (Reg.operands [.gpr 2, .gpr 5, .gpr 0] [])) #v[61, 5, 55]
    (.letOp (n := 65) (.out (π.pc code 197) (cmpR64Imm8Effect (π.pc code 197) 15 0x4) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 66) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (cmpR64Imm8Effect (π.pc code 197) 15 0x4) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 43, RegMap.args [(0, 55), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 42, RegMap.args [(0, 55), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 183) (movsxdR64M32Effect (π.pc code 183) 3 0 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 183) (ForAllInputs (DataLoadPre (π.pc code 183) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 183) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (π.pc code 183) 3 0 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 184) (movzxR32M8Effect (π.pc code 184) 6 2 (.sib 12 none 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 184) (ForAllInputs (DataLoadPre (π.pc code 184) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x1)) s ((π.pc code 184) + BitVec.ofNat 64 6)) 1)) (movzxR32M8Effect (π.pc code 184) 6 2 (.sib 12 none 0 (.d8 0x1))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 185) (leaR32Effect (π.pc code 185) 3 1 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (leaR32Effect (π.pc code 185) 3 1 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 186) (addR32Imm8Effect (π.pc code 186) 3 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (addR32Imm8Effect (π.pc code 186) 3 2 0x3) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 187) (ForAllInputs (DataStorePre (π.pc code 187) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 187) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 187) 1 (.base 14 .none)) (Reg.operands [.gpr 1, .gpr 14] [])) #v[59, 14]
    (.letOp (n := 64) (.exec (π.pc code 188) (ForAllInputs (DataStorePre (π.pc code 188) (fun s => AddrMode.addr (.sib 5 (some 0) 2 (.d8 0x0)) s ((π.pc code 188) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 188) 2 (.sib 5 (some 0) 2 (.d8 0x0))) (Reg.operands [.gpr 2, .gpr 5, .gpr 0] [])) #v[61, 5, 55]
    (.letOp (n := 65) (.out (π.pc code 189) (cmpR64Imm8Effect (π.pc code 189) 15 0x2) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 66) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (cmpR64Imm8Effect (π.pc code 189) 15 0x2) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 43, RegMap.args [(0, 55), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 41, RegMap.args [(0, 55), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 177) (movzxR32M8Effect (π.pc code 177) 5 0 (.sib 12 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 177) (ForAllInputs (DataLoadPre (π.pc code 177) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 177) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 177) 5 0 (.sib 12 none 0 .none)) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 178) (ForAllInputs (DataStorePre (π.pc code 178) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 178) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 178) 1 (.base 14 .none)) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 14]
    (.letOp (n := 58) (.out (π.pc code 179) (addR32Imm8Effect (π.pc code 179) 3 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (addR32Imm8Effect (π.pc code 179) 3 0 0x3) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 180) (ForAllInputs (DataStorePre (π.pc code 180) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 180) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 180) 0 (.base 2 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[58, 2]
    (.letOp (n := 61) (.out (π.pc code 181) (cmpR64Imm8Effect (π.pc code 181) 15 0x1) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (cmpR64Imm8Effect (π.pc code 181) 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 43, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 40, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 172) (leaR64Effect (π.pc code 172) 2 (.sib 12 (some 15) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12, .gpr 15] []) (.reg (.gpr 2))) #v[12, 15]
    (.letOp (n := 56) (.exec (π.pc code 172) (fun s => s.RIP = (π.pc code 172)) (leaR64Effect (π.pc code 172) 2 (.sib 12 (some 15) 0 .none)) (Reg.operands [.gpr 12, .gpr 15] [])) #v[12, 15]
    (.letOp (n := 57) (.out (π.pc code 173) (addR64Imm8Effect (π.pc code 173) 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 173) (fun s => s.RIP = (π.pc code 173)) (addR64Imm8Effect (π.pc code 173) 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 174) (cmpR64Imm8Effect (π.pc code 174) 15 0x4) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (cmpR64Imm8Effect (π.pc code 174) 15 0x4) (Reg.operands [.gpr 15] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 175) (atFlags (condHolds 5) (setccR8Effect (π.pc code 175) 3 1)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 1))) #v[1, 59]
    (.letOp (n := 62) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 175) 3 1)) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[1, 59]
    (.terminate (.br ⟨.local 35, RegMap.args [(0, 0), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 171) (addR64Imm8Effect (π.pc code 171) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (addR64Imm8Effect (π.pc code 171) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 0), (1, 1), (3, 55), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 169) (testR8R8Effect (π.pc code 169) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (testR8R8Effect (π.pc code 169) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 28, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 37, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 162) (ForAllInputs (DataStorePre (π.pc code 162) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 162) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 162) 2 0 (.base 2 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 56) (.out (π.pc code 163) (movzxR32M8Effect (π.pc code 163) 4 0 (.base 3 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 163) (ForAllInputs (DataLoadPre (π.pc code 163) (fun s => AddrMode.addr (.base 3 (.d8 0x1)) s ((π.pc code 163) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 163) 4 0 (.base 3 (.d8 0x1))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 164) (ForAllInputs (DataStorePre (π.pc code 164) (fun s => AddrMode.addr (.sib 12 (some 15) 0 .none) s ((π.pc code 164) + BitVec.ofNat 64 5)) 1)) (movM8Imm8RexEffect (π.pc code 164) (.sib 12 (some 15) 0 .none) 0x0) (Reg.operands [.gpr 12, .gpr 15] [])) #v[12, 15]
    (.letOp (n := 59) (.out (π.pc code 165) (movR32R32Effect (π.pc code 165) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (movR32R32Effect (π.pc code 165) 2 2 0) (Reg.operands [.gpr 0] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 166) (andR32Imm32Effect (π.pc code 166) 6 2 0xc0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (andR32Imm32Effect (π.pc code 166) 6 2 0xc0) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 167) (cmpR32Imm32Effect (π.pc code 167) 6 2 0x80) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (cmpR32Imm32Effect (π.pc code 167) 6 2 0x80) (Reg.operands [.gpr 2] [])) #v[61]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 28, RegMap.args [(0, 56), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 36, RegMap.args [(0, 56), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 159) (movR64R64Effect (π.pc code 159) 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movR64R64Effect (π.pc code 159) 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 160) (movR32Imm32Effect (π.pc code 160) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (movR32Imm32Effect (π.pc code 160) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 161) (movR32Imm32Effect (π.pc code 161) 6 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (movR32Imm32Effect (π.pc code 161) 6 15 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 35, RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 155) (movR32R32Effect (π.pc code 155) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (movR32R32Effect (π.pc code 155) 2 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 156) (andR32Imm32Effect (π.pc code 156) 6 2 0xc0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (andR32Imm32Effect (π.pc code 156) 6 2 0xc0) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 157) (cmpR32Imm32Effect (π.pc code 157) 6 2 0x80) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (cmpR32Imm32Effect (π.pc code 157) 6 2 0x80) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 152) (addR64Imm8Effect (π.pc code 152) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (addR64Imm8Effect (π.pc code 152) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 153) (testR8R8Effect (π.pc code 153) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (testR8R8Effect (π.pc code 153) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 33, RegMap.args [(0, 0), (1, 1), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 149) (ForAllInputs (DataStorePre (π.pc code 149) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 149) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 149) 1 (.base 14 .none)) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 14]
    (.letOp (n := 56) (.exec (π.pc code 150) (ForAllInputs (DataStorePre (π.pc code 150) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 150) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 150) 0 (.base 2 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 57) (.out (π.pc code 151) (movzxR32M8Effect (π.pc code 151) 4 0 (.base 3 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 151) (ForAllInputs (DataLoadPre (π.pc code 151) (fun s => AddrMode.addr (.base 3 (.d8 0x1)) s ((π.pc code 151) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 151) 4 0 (.base 3 (.d8 0x1))) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 146) (movR32M32LowEffect (π.pc code 146) 0 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 146) (ForAllInputs (DataLoadPre (π.pc code 146) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 146) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 146) 0 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 147) (cmpR32Imm8Effect (π.pc code 147) 3 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (cmpR32Imm8Effect (π.pc code 147) 3 0 0xff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 39, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 31, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 141) (movsxdR64M32Effect (π.pc code 141) 3 2 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 141) (ForAllInputs (DataLoadPre (π.pc code 141) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 141) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (π.pc code 141) 3 2 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 142) (leaR32Effect (π.pc code 142) 3 1 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (leaR32Effect (π.pc code 142) 3 1 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 143) (leaR64Effect (π.pc code 143) 2 (.sib 5 (some 2) 2 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5, .gpr 2] []) (.reg (.gpr 2))) #v[5, 55]
    (.letOp (n := 60) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (leaR64Effect (π.pc code 143) 2 (.sib 5 (some 2) 2 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 2] [])) #v[5, 55]
    (.letOp (n := 61) (.out (π.pc code 144) (testR64R64Effect (π.pc code 144) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 62) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (testR64R64Effect (π.pc code 144) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 39, RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 133) (movsxdR64M32Effect (π.pc code 133) 4 2 (.base 13 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 133) (ForAllInputs (DataLoadPre (π.pc code 133) (fun s => AddrMode.addr (.base 13 (.d8 0x18)) s ((π.pc code 133) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 133) 4 2 (.base 13 (.d8 0x18))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 134) (movR64M64Effect (π.pc code 134) 6 (.base 13 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 13] []) (.reg (.gpr 6))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 134) (ForAllInputs (DataLoadPre (π.pc code 134) (fun s => AddrMode.addr (.base 13 (.d8 0x10)) s ((π.pc code 134) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 134) 6 (.base 13 (.d8 0x10))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 135) (movR32Imm32Effect (π.pc code 135) 5 1 0x10) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (movR32Imm32Effect (π.pc code 135) 5 1 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 136) (movR32Imm32Effect (π.pc code 136) 6 8 0x401560) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (movR32Imm32Effect (π.pc code 136) 6 8 0x401560) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 137) (leaR64Effect (π.pc code 137) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (leaR64Effect (π.pc code 137) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 138) (ForAllInputs (DataStorePre (π.pc code 138) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 138) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 138) 12 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 12, .gpr 4] [])) #v[12, 4]
    (.letOp (n := 66) (.exec (π.pc code 139) (ForAllInputs (DataStorePre (π.pc code 139) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 139) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 139) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 140) (callEffect (fun _ => (π.sym "bsearch")) (π.pc code 141)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 140) (ForAllInputs (DataPushPre (π.pc code 140))) (callEffect (fun _ => (π.sym "bsearch")) (π.pc code 141)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 141⟩) #v[]
    (.terminate (.call ⟨.fn "bsearch", RegMap.args [(0, 0), (1, 59), (2, 55), (3, 3), (4, 67), (5, 5), (6, 57), (7, 63), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 29, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b27 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 5, RegMap.args (entryMap (live 27)) 55⟩)

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 125) (movsxdR64M32Effect (π.pc code 125) 3 0 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 125) (ForAllInputs (DataLoadPre (π.pc code 125) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 125) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (π.pc code 125) 3 0 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 126) (leaR32Effect (π.pc code 126) 3 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (leaR32Effect (π.pc code 126) 3 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 127) (ForAllInputs (DataStorePre (π.pc code 127) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 127) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 127) 2 (.base 14 .none)) (Reg.operands [.gpr 2, .gpr 14] [])) #v[57, 14]
    (.letOp (n := 60) (.exec (π.pc code 128) (ForAllInputs (DataStorePre (π.pc code 128) (fun s => AddrMode.addr (.sib 5 (some 0) 2 (.d8 0x0)) s ((π.pc code 128) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 128) 1 (.sib 5 (some 0) 2 (.d8 0x0))) (Reg.operands [.gpr 1, .gpr 5, .gpr 0] [])) #v[1, 5, 55]
    (.letOp (n := 61) (.out (π.pc code 129) (movzxR32M8Effect (π.pc code 129) 3 0 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 129) (ForAllInputs (DataLoadPre (π.pc code 129) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 129) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 129) 3 0 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 130) (testR8R8Effect (π.pc code 130) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[61, 61]
    (.letOp (n := 64) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (testR8R8Effect (π.pc code 130) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[61, 61]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 33, RegMap.args [(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 27, RegMap.args [(0, 61), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 124) (movR32M32LowEffect (π.pc code 124) 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 124) (ForAllInputs (DataLoadPre (π.pc code 124) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 124) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 124) 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 26, RegMap.args [(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 122) (testR64R64Effect (π.pc code 122) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (testR64R64Effect (π.pc code 122) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 51, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 25, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 114) (movR64M64Effect (π.pc code 114) 6 (.base 13 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 13] []) (.reg (.gpr 6))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 114) (ForAllInputs (DataLoadPre (π.pc code 114) (fun s => AddrMode.addr (.base 13 (.d8 0x10)) s ((π.pc code 114) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 114) 6 (.base 13 (.d8 0x10))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 115) (movsxdR64M32Effect (π.pc code 115) 4 2 (.base 13 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 115) (ForAllInputs (DataLoadPre (π.pc code 115) (fun s => AddrMode.addr (.base 13 (.d8 0x18)) s ((π.pc code 115) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 115) 4 2 (.base 13 (.d8 0x18))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 116) (movR32Imm32Effect (π.pc code 116) 6 8 0x401560) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (movR32Imm32Effect (π.pc code 116) 6 8 0x401560) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 117) (movR32Imm32Effect (π.pc code 117) 5 1 0x10) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (movR32Imm32Effect (π.pc code 117) 5 1 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 118) (ForAllInputs (DataStorePre (π.pc code 118) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 118) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 118) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 119) (leaR64Effect (π.pc code 119) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (leaR64Effect (π.pc code 119) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 120) (ForAllInputs (DataStorePre (π.pc code 120) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 120) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 120) (.sib 4 none 0 (.d8 0x10)) 0x4130c5) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 121) (callEffect (fun _ => (π.sym "bsearch")) (π.pc code 122)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 121) (ForAllInputs (DataPushPre (π.pc code 121))) (callEffect (fun _ => (π.sym "bsearch")) (π.pc code 122)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 122⟩) #v[]
    (.terminate (.call ⟨.fn "bsearch", RegMap.args [(0, 0), (1, 61), (2, 57), (3, 3), (4, 67), (5, 5), (6, 55), (7, 64), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 24, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 110) (ForAllInputs (DataStorePre (π.pc code 110) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 110) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 110) 7 (.base 14 .none) 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 111) (ForAllInputs (DataStorePre (π.pc code 111) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 111) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 111) 7 (.base 5 (.d8 0x0)) 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 112) (cmpM8Imm8Effect (π.pc code 112) 3 (.base 3 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 112) (ForAllInputs (DataLoadPre (π.pc code 112) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 112) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 112) 3 (.base 3 .none) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 101) (addR64Imm8Effect (π.pc code 101) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (addR64Imm8Effect (π.pc code 101) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 102) (movR64R64Effect (π.pc code 102) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (movR64R64Effect (π.pc code 102) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 103) (popR64Effect (π.pc code 103) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 103) (popR64Effect (π.pc code 103) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 103) (ForAllInputs (DataPopPre (π.pc code 103))) (popR64Effect (π.pc code 103) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 104) (popR64Effect (π.pc code 104) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 104) (popR64Effect (π.pc code 104) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 104) (ForAllInputs (DataPopPre (π.pc code 104))) (popR64Effect (π.pc code 104) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 105) (popR64Effect (π.pc code 105) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 105) (popR64Effect (π.pc code 105) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 105) (ForAllInputs (DataPopPre (π.pc code 105))) (popR64Effect (π.pc code 105) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 106) (popR64Effect (π.pc code 106) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 106) (popR64Effect (π.pc code 106) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 106) (ForAllInputs (DataPopPre (π.pc code 106))) (popR64Effect (π.pc code 106) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 107) (popR64Effect (π.pc code 107) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 107) (popR64Effect (π.pc code 107) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 107) (ForAllInputs (DataPopPre (π.pc code 107))) (popR64Effect (π.pc code 107) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 108) (popR64Effect (π.pc code 108) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 108) (popR64Effect (π.pc code 108) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 108) (ForAllInputs (DataPopPre (π.pc code 108))) (popR64Effect (π.pc code 108) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.terminate (.br ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 97) (leaR32Effect (π.pc code 97) 3 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (leaR32Effect (π.pc code 97) 3 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 98) (movsxdR64R32Effect (π.pc code 98) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (movsxdR64R32Effect (π.pc code 98) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 99) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 99) 0 (.base 14 .none)) (Reg.operands [.gpr 0, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 100) (ForAllInputs (DataStorePre (π.pc code 100) (fun s => AddrMode.addr (.sib 5 (some 2) 2 (.d8 0x0)) s ((π.pc code 100) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 100) 8 (.sib 5 (some 2) 2 (.d8 0x0)) 0x2) (Reg.operands [.gpr 5, .gpr 2] [])) #v[5, 57]
    (.terminate (.br ⟨.local 21, RegMap.args [(0, 55), (1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (cmpM8Imm8Effect (π.pc code 95) 5 (.sib 4 none 0 (.d8 0xc)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 95) (ForAllInputs (DataLoadPre (π.pc code 95) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 95) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 95) 5 (.sib 4 none 0 (.d8 0xc)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 92) (ForAllInputs (DataStorePre (π.pc code 92) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 92) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 92) 2 (.base 14 .none)) (Reg.operands [.gpr 2, .gpr 14] [])) #v[2, 14]
    (.letOp (n := 56) (.out (π.pc code 93) (cmpR32Imm8Effect (π.pc code 93) 3 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 57) (.out (π.pc code 93) (cmpR32Imm8Effect (π.pc code 93) 3 2 0x1) (EffectPart.reads (.flag .SF) [.gpr 2] []) (.flag .SF)) #v[2]
    (.letOp (n := 58) (.out (π.pc code 93) (cmpR32Imm8Effect (π.pc code 93) 3 2 0x1) (EffectPart.reads (.flag .OF) [.gpr 2] []) (.flag .OF)) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (cmpR32Imm8Effect (π.pc code 93) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.pure (condOp 15)) #v[56, 57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 56), (20, 57), (21, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 56), (20, 57), (21, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 85) (movR32M32LowEffect (π.pc code 85) 2 (.sib 5 (some 0) 2 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5, .gpr 0] []) (.reg (.gpr 2))) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.sib 5 (some 0) 2 (.d8 0x4)) s ((π.pc code 85) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 85) 2 (.sib 5 (some 0) 2 (.d8 0x4))) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.letOp (n := 57) (.exec (π.pc code 86) (ForAllInputs (DataStorePre (π.pc code 86) (fun s => AddrMode.addr (.sib 5 (some 0) 2 (.d8 0x0)) s ((π.pc code 86) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 86) 2 (.sib 5 (some 0) 2 (.d8 0x0))) (Reg.operands [.gpr 2, .gpr 5, .gpr 0] [])) #v[55, 5, 0]
    (.letOp (n := 58) (.out (π.pc code 87) (movR32M32Effect (π.pc code 87) 3 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 14] []) (.reg (.gpr 3))) #v[14]
    (.letOp (n := 59) (.exec (π.pc code 87) (ForAllInputs (DataLoadPre (π.pc code 87) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 87) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 87) 3 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 60) (.out (π.pc code 88) (addR64Imm8Effect (π.pc code 88) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (addR64Imm8Effect (π.pc code 88) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.out (π.pc code 89) (leaR32Effect (π.pc code 89) 3 2 (.base 3 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[58]
    (.letOp (n := 63) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (leaR32Effect (π.pc code 89) 3 2 (.base 3 (.d8 0xff))) (Reg.operands [.gpr 3] [])) #v[58]
    (.letOp (n := 64) (.out (π.pc code 90) (cmpR32R32Effect (π.pc code 90) 2 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[62, 60]
    (.letOp (n := 65) (.out (π.pc code 90) (cmpR32R32Effect (π.pc code 90) 2 2 0) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 0] []) (.flag .SF)) #v[62, 60]
    (.letOp (n := 66) (.out (π.pc code 90) (cmpR32R32Effect (π.pc code 90) 2 2 0) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 0] []) (.flag .OF)) #v[62, 60]
    (.letOp (n := 67) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (cmpR32R32Effect (π.pc code 90) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[62, 60]
    (.letOp (n := 68) (.pure (condOp 15)) #v[64, 65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 17, RegMap.args [(0, 60), (1, 1), (2, 62), (3, 58), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 18, RegMap.args [(0, 60), (1, 1), (2, 62), (3, 58), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (cdqeEffect (π.pc code 83) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (cdqeEffect (π.pc code 83) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (fun _ => nopEffect (π.pc code 84) 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (movR32M32LowEffect (π.pc code 75) 7 (.sib 4 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 75) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 75) 7 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 76) (movsxdR64R32Effect (π.pc code 76) 3 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movsxdR64R32Effect (π.pc code 76) 3 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.exec (π.pc code 77) (ForAllInputs (DataStorePre (π.pc code 77) (fun s => AddrMode.addr (.sib 5 (some 0) 2 (.d8 0x0)) s ((π.pc code 77) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 77) 7 (.sib 5 (some 0) 2 (.d8 0x0))) (Reg.operands [.gpr 7, .gpr 5, .gpr 0] [])) #v[55, 5, 57]
    (.letOp (n := 60) (.out (π.pc code 78) (leaR32Effect (π.pc code 78) 3 0 (.base 3 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (leaR32Effect (π.pc code 78) 3 0 (.base 3 (.d8 0x1))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 62) (.out (π.pc code 79) (movR32M32Effect (π.pc code 79) 3 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 14] []) (.reg (.gpr 3))) #v[14]
    (.letOp (n := 63) (.exec (π.pc code 79) (ForAllInputs (DataLoadPre (π.pc code 79) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 79) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 79) 3 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 64) (.out (π.pc code 80) (leaR32Effect (π.pc code 80) 3 2 (.base 3 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (leaR32Effect (π.pc code 80) 3 2 (.base 3 (.d8 0xff))) (Reg.operands [.gpr 3] [])) #v[62]
    (.letOp (n := 66) (.out (π.pc code 81) (cmpR32R32Effect (π.pc code 81) 2 0 2) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 2] []) (.flag .SF)) #v[60, 64]
    (.letOp (n := 67) (.out (π.pc code 81) (cmpR32R32Effect (π.pc code 81) 2 0 2) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 2] []) (.flag .OF)) #v[60, 64]
    (.letOp (n := 68) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (cmpR32R32Effect (π.pc code 81) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[60, 64]
    (.letOp (n := 69) (.pure (condOp 13)) #v[66, 67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 18, RegMap.args [(0, 60), (1, 1), (2, 64), (3, 62), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 16, RegMap.args [(0, 60), (1, 1), (2, 64), (3, 62), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (20, 66), (21, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 73) (cmpR32Imm8Effect (π.pc code 73) 3 3 0xff) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (cmpR32Imm8Effect (π.pc code 73) 3 3 0xff) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (movR32M32Effect (π.pc code 68) 2 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 68) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 68) 2 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 69) (addR64Imm8Effect (π.pc code 69) 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (addR64Imm8Effect (π.pc code 69) 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 70) (leaR32Effect (π.pc code 70) 3 0 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (leaR32Effect (π.pc code 70) 3 0 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 71) (cmpR32R32Effect (π.pc code 71) 3 0 15) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 15] []) (.flag .ZF)) #v[59, 57]
    (.letOp (n := 62) (.out (π.pc code 71) (cmpR32R32Effect (π.pc code 71) 3 0 15) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 15] []) (.flag .SF)) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 71) (cmpR32R32Effect (π.pc code 71) 3 0 15) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 15] []) (.flag .OF)) #v[59, 57]
    (.letOp (n := 64) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (cmpR32R32Effect (π.pc code 71) 3 0 15) (Reg.operands [.gpr 0, .gpr 15] [])) #v[59, 57]
    (.letOp (n := 65) (.pure (condOp 15)) #v[61, 62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 8, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 14, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 58) (movR64M64Effect (π.pc code 58) 2 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 58) (ForAllInputs (DataLoadPre (π.pc code 58) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 58) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 58) 2 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 59) (movsxdR64R32Effect (π.pc code 59) 3 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (movsxdR64R32Effect (π.pc code 59) 3 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 60) (movssXmmM32Effect (π.pc code 60) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 60) (ForAllInputs (DataLoadPre (π.pc code 60) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 60) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 60) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 61) (movssXmmM32Effect (π.pc code 61) 5 0 (.sib 2 (some 1) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 2, .gpr 1] []) (.reg (.xmm 0))) #v[55, 57]
    (.letOp (n := 62) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.sib 2 (some 1) 2 .none) s ((π.pc code 61) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 61) 5 0 (.sib 2 (some 1) 2 .none)) (Reg.operands [.gpr 2, .gpr 1] [])) #v[55, 57]
    (.letOp (n := 63) (.out (π.pc code 62) (comissXmmXmmEffect (π.pc code 62) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[61, 59, 39]
    (.letOp (n := 64) (.out (π.pc code 62) (comissXmmXmmEffect (π.pc code 62) 3 0 1) (EffectPart.reads (.flag .CF) [.xmm 0, .xmm 1, .mxcsr] []) (.flag .CF)) #v[61, 59, 39]
    (.letOp (n := 65) (.out (π.pc code 62) (comissXmmXmmEffect (π.pc code 62) 3 0 1) (EffectPart.reads (.flag .ZF) [.xmm 0, .xmm 1, .mxcsr] []) (.flag .ZF)) #v[61, 59, 39]
    (.letOp (n := 66) (.exec (π.pc code 62) (FpMasked (fun s => s.RIP = (π.pc code 62))) (comissXmmXmmEffect (π.pc code 62) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[61, 59, 39]
    (.letOp (n := 67) (.out (π.pc code 63) (atFlags (condHolds 6) (cmovR32M32Effect (π.pc code 63) 5 0 (.sib 4 none 0 (.d8 0x4)))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF, .gpr 4] [.CF, .ZF]) (.reg (.gpr 0))) #v[0, 4, 64, 65]
    (.letOp (n := 68) (.exec (π.pc code 63) (ForAllInputs (DataLoadPre (π.pc code 63) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 63) + BitVec.ofNat 64 5)) 4)) (atFlags (condHolds 6) (cmovR32M32Effect (π.pc code 63) 5 0 (.sib 4 none 0 (.d8 0x4)))) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF, .gpr 4] [.CF, .ZF])) #v[0, 4, 64, 65]
    (.letOp (n := 69) (.out (π.pc code 64) (maxssXmmXmmEffect (π.pc code 64) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[61, 59, 63]
    (.letOp (n := 70) (.out (π.pc code 64) (maxssXmmXmmEffect (π.pc code 64) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[61, 59, 63]
    (.letOp (n := 71) (.exec (π.pc code 64) (FpMasked (fun s => s.RIP = (π.pc code 64))) (maxssXmmXmmEffect (π.pc code 64) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[61, 59, 63]
    (.letOp (n := 72) (.exec (π.pc code 65) (ForAllInputs (DataStorePre (π.pc code 65) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 65) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 65) 0 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[67, 4]
    (.letOp (n := 73) (.out (π.pc code 66) (atFlags (condHolds 7) (cmovR32R32Effect (π.pc code 66) 4 3 15)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 3))) #v[3, 15, 64, 65]
    (.letOp (n := 74) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (atFlags (condHolds 7) (cmovR32R32Effect (π.pc code 66) 4 3 15)) (Reg.operands [.gpr 3, .gpr 15, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[3, 15, 64, 65]
    (.letOp (n := 75) (.exec (π.pc code 67) (ForAllInputs (DataStorePre (π.pc code 67) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 67) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 67) 6 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[70, 4]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 67), (1, 57), (2, 55), (3, 73), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 64), (19, 65), (22, 22), (23, 70), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 69), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movR32M32LowEffect (π.pc code 55) 0 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 55) (ForAllInputs (DataLoadPre (π.pc code 55) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 55) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 55) 0 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 56) (cmpR32Imm8Effect (π.pc code 56) 3 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (cmpR32Imm8Effect (π.pc code 56) 3 0 0xff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 13, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 12, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (testR64R64Effect (π.pc code 53) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (testR64R64Effect (π.pc code 53) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movR64M64Effect (π.pc code 45) 6 (.base 13 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 13] []) (.reg (.gpr 6))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.base 13 (.d8 0x10)) s ((π.pc code 45) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 45) 6 (.base 13 (.d8 0x10))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 46) (movsxdR64M32Effect (π.pc code 46) 4 2 (.base 13 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 46) (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.base 13 (.d8 0x18)) s ((π.pc code 46) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 46) 4 2 (.base 13 (.d8 0x18))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.out (π.pc code 47) (movR32Imm32Effect (π.pc code 47) 6 8 0x401560) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR32Imm32Effect (π.pc code 47) 6 8 0x401560) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 48) (movR32Imm32Effect (π.pc code 48) 5 1 0x10) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR32Imm32Effect (π.pc code 48) 5 1 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 49) (leaR64Effect (π.pc code 49) 7 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (leaR64Effect (π.pc code 49) 7 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 50) (ForAllInputs (DataStorePre (π.pc code 50) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 50) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 50) 12 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 12, .gpr 4] [])) #v[12, 4]
    (.letOp (n := 66) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 51) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 51) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 52) (callEffect (fun _ => (π.sym "bsearch")) (π.pc code 53)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 52) (ForAllInputs (DataPushPre (π.pc code 52))) (callEffect (fun _ => (π.sym "bsearch")) (π.pc code 53)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 53⟩) #v[]
    (.terminate (.call ⟨.fn "bsearch", RegMap.args [(0, 0), (1, 61), (2, 57), (3, 3), (4, 67), (5, 5), (6, 55), (7, 63), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (movR64M64Effect (π.pc code 36) 0 (.base 13 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 36) (ForAllInputs (DataLoadPre (π.pc code 36) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 36) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 36) 0 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 37) (movsxdR64M32Effect (π.pc code 37) 5 2 (.sib 5 (some 15) 2 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5, .gpr 15] []) (.reg (.gpr 2))) #v[5, 15]
    (.letOp (n := 58) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.sib 5 (some 15) 2 (.d8 0x4)) s ((π.pc code 37) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 37) 5 2 (.sib 5 (some 15) 2 (.d8 0x4))) (Reg.operands [.gpr 5, .gpr 15] [])) #v[5, 15]
    (.letOp (n := 59) (.out (π.pc code 38) (movR32Imm32Effect (π.pc code 38) 5 6 0x41309b) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR32Imm32Effect (π.pc code 38) 5 6 0x41309b) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 39) (movR64R64Effect (π.pc code 39) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 62) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64R64Effect (π.pc code 39) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 63) (.out (π.pc code 40) (movR64M64Effect (π.pc code 40) 1 (.sib 0 (some 2) 3 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 2] []) (.reg (.gpr 1))) #v[55, 57]
    (.letOp (n := 64) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.sib 0 (some 2) 3 .none) s ((π.pc code 40) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 40) 1 (.sib 0 (some 2) 3 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 57]
    (.letOp (n := 65) (.out (π.pc code 41) (movsxdR64M32Effect (π.pc code 41) 5 2 (.sib 5 (some 15) 2 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5, .gpr 15] []) (.reg (.gpr 2))) #v[5, 15]
    (.letOp (n := 66) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.sib 5 (some 15) 2 (.d8 0x0)) s ((π.pc code 41) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 41) 5 2 (.sib 5 (some 15) 2 (.d8 0x0))) (Reg.operands [.gpr 5, .gpr 15] [])) #v[5, 15]
    (.letOp (n := 67) (.out (π.pc code 42) (movR64M64Effect (π.pc code 42) 2 (.sib 0 (some 2) 3 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0, .gpr 2] []) (.reg (.gpr 2))) #v[55, 65]
    (.letOp (n := 68) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.sib 0 (some 2) 3 .none) s ((π.pc code 42) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 42) 2 (.sib 0 (some 2) 3 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 65]
    (.letOp (n := 69) (.out (π.pc code 43) (xorR32R32Effect (π.pc code 43) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (xorR32R32Effect (π.pc code 43) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 44) (callEffect (fun _ => (π.sym "sprintf")) (π.pc code 45)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 72) (.exec (π.pc code 44) (ForAllInputs (DataPushPre (π.pc code 44))) (callEffect (fun _ => (π.sym "sprintf")) (π.pc code 45)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 73) (.const ⟨64, π.pc code 45⟩) #v[]
    (.terminate (.call ⟨.fn "sprintf", RegMap.args [(0, 69), (1, 63), (2, 67), (3, 3), (4, 71), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movssXmmM32Effect (π.pc code 30) 8 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 30) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 30) 8 2 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 31) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 31) 8 (.sib 4 none 0 (.d8 0x4)) 0xffffffff) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 32) (xorR32R32Effect (π.pc code 32) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (xorR32R32Effect (π.pc code 32) 3 15 15) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 33) (movR32Imm32Effect (π.pc code 33) 5 3 0xffffffff) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR32Imm32Effect (π.pc code 33) 5 3 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.exec (π.pc code 34) (ForAllInputs (DataStorePre (π.pc code 34) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 34) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 34) 6 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 2, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 63) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (fun _ => nopEffect (π.pc code 35) 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 8, RegMap.args [(3, 60), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (fun _ => nopEffect (π.pc code 29) 6) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (movR32M32Effect (π.pc code 26) 2 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 26) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 26) 2 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 27) (cmpR32Imm8Effect (π.pc code 27) 3 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 27) (cmpR32Imm8Effect (π.pc code 27) 3 2 0x1) (EffectPart.reads (.flag .SF) [.gpr 2] []) (.flag .SF)) #v[55]
    (.letOp (n := 59) (.out (π.pc code 27) (cmpR32Imm8Effect (π.pc code 27) 3 2 0x1) (EffectPart.reads (.flag .OF) [.gpr 2] []) (.flag .OF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (cmpR32Imm8Effect (π.pc code 27) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 14)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 23) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 23) 7 (.base 14 .none) 0x0) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 56) (.out (π.pc code 24) (cmpM8Imm8Effect (π.pc code 24) 3 (.base 3 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 24) (ForAllInputs (DataLoadPre (π.pc code 24) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 24) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 24) 3 (.base 3 .none) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.pure (condOp 5)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 23, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 21) (testR8R8Effect (π.pc code 21) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (testR8R8Effect (π.pc code 21) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR32M32Effect (π.pc code 17) 0 (.base 13 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 13 (.d8 0x1c)) s ((π.pc code 17) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 17) 0 (.base 13 (.d8 0x1c))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 18) (leaR32Effect (π.pc code 18) 4 7 (.sib 0 (some 0) 0 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 0] []) (.reg (.gpr 7))) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (leaR32Effect (π.pc code 18) 4 7 (.sib 0 (some 0) 0 (.d8 0x3))) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (cmpMImm8Effect (π.pc code 10) 5 64 (.base 7 (.d8 0x10)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 10) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 10) 5 64 (.base 7 (.d8 0x10)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 11) (movR64R64Effect (π.pc code 11) 13 7) (EffectPart.reads (.reg (.gpr 13)) [.gpr 7] []) (.reg (.gpr 13))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR64R64Effect (π.pc code 11) 13 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 3 6) (EffectPart.reads (.reg (.gpr 3)) [.gpr 6] []) (.reg (.gpr 3))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 3 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 13) (movR32R32Effect (π.pc code 13) 3 15 2) (EffectPart.reads (.reg (.gpr 15)) [.gpr 2] []) (.reg (.gpr 15))) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR32R32Effect (π.pc code 13) 3 15 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 63) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 5 8) (EffectPart.reads (.reg (.gpr 5)) [.gpr 8] []) (.reg (.gpr 5))) #v[8]
    (.letOp (n := 64) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 5 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 65) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 14 9) (EffectPart.reads (.reg (.gpr 14)) [.gpr 9] []) (.reg (.gpr 14))) #v[9]
    (.letOp (n := 66) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 14 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 67) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 67) ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 4), (5, 63), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 65), (15, 61), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 4), (5, 63), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 65), (15, 61), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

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
    (.letOp (n := 67) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x28) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 7) (ForAllInputs (DataStorePre (π.pc code 7) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 7) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 7) 1 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 67]
    (.letOp (n := 70) (.out (π.pc code 8) (testR64R64Effect (π.pc code 8) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 71) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (testR64R64Effect (π.pc code 8) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 72) (.pure (condOp 4)) #v[70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 52, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) .nil .nil)
    (.node (b47 π) .nil .nil)) (.node (b23 π) (.node (b39 π) .nil .nil) .nil)) (.node (b11 π)
    (.node (b19 π) (.node (b35 π) .nil .nil) (.node (b51 π) .nil .nil)) (.node (b27 π) (.node
    (b43 π) .nil .nil) .nil))) (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node
    (b33 π) .nil .nil) (.node (b49 π) .nil .nil)) (.node (b25 π) (.node (b41 π) .nil .nil) .nil))
    (.node (b13 π) (.node (b21 π) (.node (b37 π) .nil .nil) (.node (b53 π) .nil .nil)) (.node
    (b29 π) (.node (b45 π) .nil .nil) .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node
    (b16 π) (.node (b32 π) .nil .nil) (.node (b48 π) .nil .nil)) (.node (b24 π) (.node
    (b40 π) .nil .nil) .nil)) (.node (b12 π) (.node (b20 π) (.node (b36 π) .nil .nil) (.node
    (b52 π) .nil .nil)) (.node (b28 π) (.node (b44 π) .nil .nil) .nil))) (.node (b6 π) (.node
    (b10 π) (.node (b18 π) (.node (b34 π) .nil .nil) (.node (b50 π) .nil .nil)) (.node (b26 π)
    (.node (b42 π) .nil .nil) .nil)) (.node (b14 π) (.node (b22 π) (.node (b38 π) .nil .nil)
    (.node (b54 π) .nil .nil)) (.node (b30 π) (.node (b46 π) .nil .nil) .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"encode", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x404670 : Nat := 0
noncomputable abbrev block_0x40468b : Nat := 1
noncomputable abbrev block_0x4046a5 : Nat := 2
noncomputable abbrev block_0x4046b2 : Nat := 3
noncomputable abbrev block_0x4046be : Nat := 4
noncomputable abbrev block_0x4046ce : Nat := 5
noncomputable abbrev block_0x4046da : Nat := 6
noncomputable abbrev block_0x4046e0 : Nat := 7
noncomputable abbrev block_0x404700 : Nat := 8
noncomputable abbrev block_0x404725 : Nat := 9
noncomputable abbrev block_0x404750 : Nat := 10
noncomputable abbrev block_0x404755 : Nat := 11
noncomputable abbrev block_0x40475d : Nat := 12
noncomputable abbrev block_0x404789 : Nat := 13
noncomputable abbrev block_0x40479c : Nat := 14
noncomputable abbrev block_0x4047a1 : Nat := 15
noncomputable abbrev block_0x4047b9 : Nat := 16
noncomputable abbrev block_0x4047c0 : Nat := 17
noncomputable abbrev block_0x4047d6 : Nat := 18
noncomputable abbrev block_0x4047e2 : Nat := 19
noncomputable abbrev block_0x4047e9 : Nat := 20
noncomputable abbrev block_0x4047fa : Nat := 21
noncomputable abbrev block_0x404810 : Nat := 22
noncomputable abbrev block_0x404827 : Nat := 23
noncomputable abbrev block_0x404856 : Nat := 24
noncomputable abbrev block_0x40485f : Nat := 25
noncomputable abbrev block_0x404862 : Nat := 26
noncomputable abbrev block_0x404876 : Nat := 27
noncomputable abbrev block_0x404880 : Nat := 28
noncomputable abbrev block_0x4048ab : Nat := 29
noncomputable abbrev block_0x4048bf : Nat := 30
noncomputable abbrev block_0x4048c7 : Nat := 31
noncomputable abbrev block_0x4048d0 : Nat := 32
noncomputable abbrev block_0x4048dc : Nat := 33
noncomputable abbrev block_0x4048f0 : Nat := 34
noncomputable abbrev block_0x4048fe : Nat := 35
noncomputable abbrev block_0x40491d : Nat := 36
noncomputable abbrev block_0x404925 : Nat := 37
noncomputable abbrev block_0x404929 : Nat := 38
noncomputable abbrev block_0x404940 : Nat := 39
noncomputable abbrev block_0x404953 : Nat := 40
noncomputable abbrev block_0x40496f : Nat := 41
noncomputable abbrev block_0x40498b : Nat := 42
noncomputable abbrev block_0x4049a1 : Nat := 43
noncomputable abbrev block_0x4049b0 : Nat := 44
noncomputable abbrev block_0x4049b8 : Nat := 45
noncomputable abbrev block_0x4049cd : Nat := 46
noncomputable abbrev block_0x4049dc : Nat := 47
noncomputable abbrev block_0x404a00 : Nat := 48
noncomputable abbrev block_0x404a18 : Nat := 49
noncomputable abbrev block_0x404a2a : Nat := 50
noncomputable abbrev block_0x404a2f : Nat := 51
noncomputable abbrev block_0x404a39 : Nat := 52
noncomputable abbrev block_0x404a54 : Nat := 53
noncomputable abbrev block_0x404a5e : Nat := 54

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 55 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 55 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.encode
