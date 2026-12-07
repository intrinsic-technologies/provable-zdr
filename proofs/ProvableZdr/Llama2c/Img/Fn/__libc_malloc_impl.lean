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
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__libc_malloc_impl

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x48, 0xB8, 0xFE, 0xEF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F, 0x41, 0x57, 0x41, 0x56, 0x41, 0x55,
    0x41, 0x54, 0x55, 0x53, 0x48, 0x83, 0xEC, 0x18, 0x48, 0x39, 0xF8, 0x0F, 0x82, 0x47, 0x01, 0x00,
    0x00, 0x48, 0x89, 0xFD, 0x48, 0x81, 0xFF, 0xEB, 0xFF, 0x01, 0x00, 0x0F, 0x87, 0x49, 0x01, 0x00,
    0x00, 0x48, 0x8D, 0x47, 0x03, 0x48, 0x89, 0xC2, 0x48, 0xC1, 0xEA, 0x04, 0x48, 0x3D, 0x9F, 0x00,
    0x00, 0x00, 0x76, 0x6E, 0x48, 0x8D, 0x4A, 0x01, 0x48, 0x8D, 0x35, 0x00, 0x00, 0x00, 0x00, 0x89,
    0xCA, 0x89, 0xC8, 0xD1, 0xEA, 0xC1, 0xE8, 0x02, 0x09, 0xD0, 0x89, 0xC2, 0xC1, 0xEA, 0x02, 0x09,
    0xD0, 0x89, 0xC2, 0xC1, 0xEA, 0x04, 0x09, 0xD0, 0x89, 0xC2, 0xC1, 0xEA, 0x08, 0x09, 0xD0, 0x8D,
    0x50, 0x01, 0xF7, 0xD0, 0x21, 0xD0, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x69, 0xC0, 0x29,
    0xE6, 0x6B, 0x07, 0xC1, 0xE8, 0x1B, 0x0F, 0xBE, 0x04, 0x02, 0x8D, 0x14, 0x85, 0xFC, 0xFF, 0xFF,
    0xFF, 0x8D, 0x42, 0x01, 0x48, 0x98, 0x0F, 0xB7, 0x3C, 0x46, 0x8D, 0x42, 0x02, 0x48, 0x39, 0xCF,
    0x0F, 0x42, 0xD0, 0x48, 0x63, 0xDA, 0x0F, 0xB7, 0x04, 0x5E, 0x48, 0x39, 0xC8, 0x73, 0x06, 0x83,
    0xC2, 0x01, 0x48, 0x63, 0xDA, 0x0F, 0xB6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x35, 0x00,
    0x00, 0x00, 0x00, 0x84, 0xC0, 0x0F, 0x85, 0xA7, 0x01, 0x00, 0x00, 0x4C, 0x8D, 0x2D, 0x00, 0x00,
    0x00, 0x00, 0x4D, 0x8B, 0x7C, 0xDD, 0x50, 0x4D, 0x85, 0xFF, 0x0F, 0x85, 0xD5, 0x01, 0x00, 0x00,
    0x83, 0xFA, 0x03, 0x0F, 0x8E, 0xC3, 0x01, 0x00, 0x00, 0x83, 0xFA, 0x1F, 0x7F, 0x49, 0x83, 0xFA,
    0x06, 0x74, 0x44, 0xF6, 0xC2, 0x01, 0x75, 0x3F, 0x49, 0x83, 0xBC, 0xDD, 0xD0, 0x01, 0x00, 0x00,
    0x00, 0x75, 0x34, 0x89, 0xD6, 0x83, 0xCE, 0x01, 0x48, 0x63, 0xC6, 0x4D, 0x8B, 0x7C, 0xC5, 0x50,
    0x49, 0x8B, 0x8C, 0xC5, 0xD0, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xFF, 0x0F, 0x84, 0x7B, 0x01, 0x00,
    0x00, 0x41, 0x8B, 0x47, 0x18, 0x85, 0xC0, 0x0F, 0x84, 0x5A, 0x01, 0x00, 0x00, 0x48, 0x83, 0xF9,
    0x0C, 0x0F, 0x86, 0xE2, 0x01, 0x00, 0x00, 0x89, 0xD7, 0x48, 0x89, 0xEE, 0x89, 0x54, 0x24, 0x0C,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x63, 0x54, 0x24, 0x0C, 0x85, 0xC0, 0x41, 0x89, 0xC4, 0x0F,
    0x88, 0xC8, 0x01, 0x00, 0x00, 0x4D, 0x8B, 0x7C, 0xD5, 0x50, 0x8B, 0x1D, 0x00, 0x00, 0x00, 0x00,
    0x4C, 0x63, 0xE8, 0xE9, 0x87, 0x01, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x00, 0x0C,
    0x00, 0x00, 0x00, 0x31, 0xC0, 0xE9, 0xA8, 0x02, 0x00, 0x00, 0x4C, 0x8D, 0x67, 0x14, 0x45, 0x31,
    0xC9, 0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0x31, 0xFF, 0xB9, 0x22, 0x00, 0x00, 0x00, 0xBA, 0x03,
    0x00, 0x00, 0x00, 0x4C, 0x89, 0xE6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC3, 0x48, 0x83,
    0xF8, 0xFF, 0x74, 0xCF, 0x0F, 0xB6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x35, 0x00, 0x00,
    0x00, 0x00, 0x84, 0xC0, 0x75, 0x6D, 0x0F, 0xB6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x8D, 0x50, 0x01,
    0x3C, 0xFF, 0x74, 0x69, 0x88, 0x15, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49,
    0x89, 0xC7, 0x48, 0x85, 0xC0, 0x0F, 0x84, 0x7F, 0x00, 0x00, 0x00, 0x48, 0x89, 0x58, 0x10, 0x45,
    0x31, 0xE4, 0x45, 0x31, 0xED, 0x48, 0x89, 0x03, 0x48, 0x8D, 0x85, 0x13, 0x10, 0x00, 0x00, 0x48,
    0x25, 0x00, 0xF0, 0xFF, 0xFF, 0x41, 0xC7, 0x47, 0x1C, 0x00, 0x00, 0x00, 0x00, 0x48, 0x0D, 0xE0,
    0x0F, 0x00, 0x00, 0x41, 0xC7, 0x47, 0x18, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0x47, 0x20, 0x8B,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x8D, 0x58, 0x01, 0x89, 0x1D, 0x00, 0x00, 0x00, 0x00, 0xE9, 0xCC,
    0x00, 0x00, 0x00, 0x4C, 0x89, 0xF7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x89, 0x48, 0x8D, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x50, 0x20, 0xEB, 0x11, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0xC6, 0x00, 0x00, 0x48, 0x83, 0xC0, 0x02, 0xC6, 0x40, 0xFF, 0x00, 0x48, 0x39, 0xC2, 0x75, 0xF0,
    0xBA, 0x01, 0x00, 0x00, 0x00, 0xE9, 0x6A, 0xFF, 0xFF, 0xFF, 0x4C, 0x89, 0xF7, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x4C, 0x89, 0xE6, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x01, 0xFF,
    0xFF, 0xFF, 0x4C, 0x89, 0xF7, 0x89, 0x54, 0x24, 0x0C, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x54,
    0x24, 0x0C, 0xE9, 0x44, 0xFE, 0xFF, 0xFF, 0x41, 0x8B, 0x47, 0x1C, 0x85, 0xC0, 0x0F, 0x85, 0x9A,
    0xFE, 0xFF, 0xFF, 0x48, 0x83, 0xC1, 0x03, 0xE9, 0x91, 0xFE, 0xFF, 0xFF, 0x48, 0x83, 0xC1, 0x03,
    0x48, 0x83, 0xF9, 0x0C, 0x0F, 0x46, 0xD6, 0xE9, 0x8B, 0xFE, 0xFF, 0xFF, 0x4D, 0x85, 0xFF, 0x0F,
    0x84, 0x82, 0xFE, 0xFF, 0xFF, 0x41, 0x8B, 0x47, 0x18, 0x89, 0xC1, 0xF7, 0xD9, 0x21, 0xC1, 0x0F,
    0x84, 0x72, 0xFE, 0xFF, 0xFF, 0x29, 0xC8, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x1D,
    0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0x47, 0x18, 0x89, 0xC8, 0xF7, 0xD8, 0x21, 0xC8, 0x69, 0xC0,
    0x29, 0xE6, 0x6B, 0x07, 0xC1, 0xE8, 0x1B, 0x4C, 0x0F, 0xBE, 0x2C, 0x02, 0x4D, 0x89, 0xEC, 0x4C,
    0x89, 0xF7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0xF6, 0x47, 0x20, 0x1F, 0x75, 0x2C, 0x49, 0x81,
    0x7F, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x76, 0x22, 0x49, 0x8B, 0x57, 0x20, 0x48, 0x81, 0xE2, 0x00,
    0xF0, 0xFF, 0xFF, 0x48, 0x83, 0xEA, 0x10, 0xEB, 0x2E, 0x89, 0xF2, 0xEB, 0x98, 0x4C, 0x89, 0xF7,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x49, 0xFE, 0xFF, 0xFF, 0x41, 0x0F, 0xB7, 0x47, 0x20, 0x48,
    0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x66, 0xC1, 0xE8, 0x06, 0x83, 0xE0, 0x3F, 0x0F, 0xB7, 0x14,
    0x42, 0xC1, 0xE2, 0x04, 0x48, 0x63, 0xD2, 0x48, 0x89, 0xD0, 0x4C, 0x0F, 0xAF, 0xEA, 0x48, 0x29,
    0xE8, 0x48, 0x8D, 0x48, 0xFC, 0x49, 0x8B, 0x47, 0x10, 0x48, 0x89, 0xCF, 0x4A, 0x8D, 0x44, 0x28,
    0x10, 0x48, 0xC1, 0xEF, 0x04, 0x80, 0x78, 0xFD, 0x00, 0x48, 0x8D, 0x74, 0x10, 0xFC, 0x0F, 0xB6,
    0xD3, 0x74, 0x0A, 0x0F, 0xB7, 0x50, 0xFE, 0x83, 0xC2, 0x01, 0x0F, 0xB6, 0xD2, 0x80, 0x78, 0xFC,
    0x00, 0x74, 0x01, 0xF4, 0x4C, 0x63, 0xC2, 0x4C, 0x39, 0xC7, 0x73, 0x35, 0x48, 0xC1, 0xE9, 0x05,
    0x48, 0x09, 0xF9, 0x49, 0x89, 0xC8, 0x49, 0xC1, 0xE8, 0x02, 0x4C, 0x09, 0xC1, 0x49, 0x89, 0xC8,
    0x49, 0xC1, 0xE8, 0x04, 0x4C, 0x09, 0xC1, 0x21, 0xCA, 0x48, 0x63, 0xCA, 0x48, 0x39, 0xCF, 0x73,
    0x10, 0x29, 0xFA, 0x83, 0xEA, 0x01, 0x48, 0x63, 0xCA, 0x48, 0x39, 0xCF, 0x73, 0x03, 0xF4, 0xEB,
    0x04, 0x85, 0xD2, 0x74, 0x15, 0x66, 0x89, 0x50, 0xFE, 0xC1, 0xE2, 0x04, 0x48, 0x63, 0xD2, 0xC6,
    0x40, 0xFD, 0xE0, 0x48, 0x01, 0xD0, 0xC6, 0x40, 0xFC, 0x00, 0x48, 0x89, 0xC2, 0x49, 0x2B, 0x57,
    0x10, 0x31, 0xC9, 0x44, 0x88, 0x60, 0xFD, 0x48, 0x83, 0xEA, 0x10, 0x48, 0xC1, 0xEA, 0x04, 0x66,
    0x89, 0x50, 0xFE, 0x48, 0x89, 0xF2, 0x48, 0x29, 0xC2, 0x29, 0xEA, 0x74, 0x1A, 0x89, 0xD1, 0xF7]

noncomputable def bytes1 : List UInt8 :=
  [0xD9, 0x48, 0x63, 0xC9, 0xC6, 0x04, 0x0E, 0x00, 0x83, 0xFA, 0x04, 0x7F, 0x24, 0x89, 0xD1, 0x44,
    0x0F, 0xB6, 0x60, 0xFD, 0xC1, 0xE1, 0x05, 0x41, 0x83, 0xE4, 0x1F, 0x41, 0x01, 0xCC, 0x44, 0x88,
    0x60, 0xFD, 0x48, 0x83, 0xC4, 0x18, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F,
    0xC3, 0x89, 0x56, 0xFC, 0xB9, 0xA0, 0xFF, 0xFF, 0xFF, 0xC6, 0x46, 0xFB, 0x00, 0x44, 0x0F, 0xB6,
    0x60, 0xFD, 0xEB, 0xD3]

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1].flatten
  instrs := [(0x0, 10), (0xa, 2), (0xc, 2), (0xe, 2), (0x10, 2), (0x12, 1), (0x13, 1), (0x14, 4),
    (0x18, 3), (0x1b, 6), (0x21, 3), (0x24, 7), (0x2b, 6), (0x31, 4), (0x35, 3), (0x38, 4),
    (0x3c, 6), (0x42, 2), (0x44, 4), (0x48, 7), (0x4f, 2), (0x51, 2), (0x53, 2), (0x55, 3),
    (0x58, 2), (0x5a, 2), (0x5c, 3), (0x5f, 2), (0x61, 2), (0x63, 3), (0x66, 2), (0x68, 2),
    (0x6a, 3), (0x6d, 2), (0x6f, 3), (0x72, 2), (0x74, 2), (0x76, 7), (0x7d, 6), (0x83, 3),
    (0x86, 4), (0x8a, 7), (0x91, 3), (0x94, 2), (0x96, 4), (0x9a, 3), (0x9d, 3), (0xa0, 3),
    (0xa3, 3), (0xa6, 4), (0xaa, 3), (0xad, 2), (0xaf, 3), (0xb2, 3), (0xb5, 7), (0xbc, 7),
    (0xc3, 2), (0xc5, 6), (0xcb, 7), (0xd2, 5), (0xd7, 3), (0xda, 6), (0xe0, 3), (0xe3, 6),
    (0xe9, 3), (0xec, 2), (0xee, 3), (0xf1, 2), (0xf3, 3), (0xf6, 2), (0xf8, 9), (0x101, 2),
    (0x103, 2), (0x105, 3), (0x108, 3), (0x10b, 5), (0x110, 8), (0x118, 3), (0x11b, 6), (0x121, 4),
    (0x125, 2), (0x127, 6), (0x12d, 4), (0x131, 6), (0x137, 2), (0x139, 3), (0x13c, 4), (0x140, 5),
    (0x145, 5), (0x14a, 2), (0x14c, 3), (0x14f, 6), (0x155, 5), (0x15a, 6), (0x160, 3), (0x163, 5),
    (0x168, 5), (0x16d, 6), (0x173, 2), (0x175, 5), (0x17a, 4), (0x17e, 3), (0x181, 6), (0x187, 2),
    (0x189, 5), (0x18e, 5), (0x193, 3), (0x196, 5), (0x19b, 3), (0x19e, 4), (0x1a2, 2), (0x1a4, 7),
    (0x1ab, 7), (0x1b2, 2), (0x1b4, 2), (0x1b6, 7), (0x1bd, 3), (0x1c0, 2), (0x1c2, 2), (0x1c4, 6),
    (0x1ca, 5), (0x1cf, 3), (0x1d2, 3), (0x1d5, 6), (0x1db, 4), (0x1df, 3), (0x1e2, 3), (0x1e5, 3),
    (0x1e8, 7), (0x1ef, 6), (0x1f5, 8), (0x1fd, 6), (0x203, 8), (0x20b, 4), (0x20f, 6), (0x215, 3),
    (0x218, 6), (0x21e, 5), (0x223, 3), (0x226, 5), (0x22b, 2), (0x22d, 7), (0x234, 4), (0x238, 2),
    (0x240, 3), (0x243, 4), (0x247, 4), (0x24b, 3), (0x24e, 2), (0x250, 5), (0x255, 5), (0x25a, 3),
    (0x25d, 5), (0x262, 3), (0x265, 3), (0x268, 5), (0x26d, 5), (0x272, 3), (0x275, 4), (0x279, 5),
    (0x27e, 4), (0x282, 5), (0x287, 4), (0x28b, 2), (0x28d, 6), (0x293, 4), (0x297, 5), (0x29c, 4),
    (0x2a0, 4), (0x2a4, 3), (0x2a7, 5), (0x2ac, 3), (0x2af, 6), (0x2b5, 4), (0x2b9, 2), (0x2bb, 2),
    (0x2bd, 2), (0x2bf, 6), (0x2c5, 2), (0x2c7, 7), (0x2ce, 6), (0x2d4, 4), (0x2d8, 2), (0x2da, 2),
    (0x2dc, 2), (0x2de, 6), (0x2e4, 3), (0x2e7, 5), (0x2ec, 3), (0x2ef, 3), (0x2f2, 5), (0x2f7, 5),
    (0x2fc, 2), (0x2fe, 8), (0x306, 2), (0x308, 4), (0x30c, 7), (0x313, 4), (0x317, 2), (0x319, 2),
    (0x31b, 2), (0x31d, 3), (0x320, 5), (0x325, 5), (0x32a, 5), (0x32f, 7), (0x336, 4), (0x33a, 3),
    (0x33d, 4), (0x341, 3), (0x344, 3), (0x347, 3), (0x34a, 4), (0x34e, 3), (0x351, 4), (0x355, 4),
    (0x359, 3), (0x35c, 5), (0x361, 4), (0x365, 4), (0x369, 5), (0x36e, 3), (0x371, 2), (0x373, 4),
    (0x377, 3), (0x37a, 3), (0x37d, 4), (0x381, 2), (0x383, 1), (0x384, 3), (0x387, 3), (0x38a, 2),
    (0x38c, 4), (0x390, 3), (0x393, 3), (0x396, 4), (0x39a, 3), (0x39d, 3), (0x3a0, 4), (0x3a4, 3),
    (0x3a7, 2), (0x3a9, 3), (0x3ac, 3), (0x3af, 2), (0x3b1, 2), (0x3b3, 3), (0x3b6, 3), (0x3b9, 3),
    (0x3bc, 2), (0x3be, 1), (0x3c1, 2), (0x3c3, 2), (0x3c5, 4), (0x3c9, 3), (0x3cc, 3), (0x3cf, 4),
    (0x3d3, 3), (0x3d6, 4), (0x3da, 3), (0x3dd, 4), (0x3e1, 2), (0x3e3, 4), (0x3e7, 4), (0x3eb, 4),
    (0x3ef, 4), (0x3f3, 3), (0x3f6, 3), (0x3f9, 2), (0x3fb, 2), (0x3fd, 2), (0x3ff, 2), (0x401, 3),
    (0x404, 4), (0x408, 3), (0x40b, 2), (0x40d, 2), (0x40f, 5), (0x414, 3), (0x417, 4), (0x41b, 3),
    (0x41e, 4), (0x422, 4), (0x426, 1), (0x427, 1), (0x428, 2), (0x42a, 2), (0x42c, 2), (0x42e, 2),
    (0x430, 1), (0x431, 3), (0x434, 5), (0x439, 4), (0x43d, 5), (0x442, 2)]
  relocs := [⟨0x4b, .pc32, "__malloc_size_classes", (-4)⟩,
    ⟨0x79, .pc32, "debruijn32.0@4138c0", (-4)⟩, ⟨0xb8, .pc32, "__libc", (-1)⟩,
    ⟨0xbf, .pc32, "__malloc_lock", (-4)⟩, ⟨0xce, .pc32, "__malloc_context", (-4)⟩,
    ⟨0x141, .plt32, "alloc_slot", (-4)⟩, ⟨0x15c, .pc32, "__malloc_context", 8⟩,
    ⟨0x169, .plt32, "__errno_location", (-4)⟩, ⟨0x197, .plt32, "__mmap", (-4)⟩,
    ⟨0x1a7, .pc32, "__libc", (-1)⟩, ⟨0x1ae, .pc32, "__malloc_lock", (-4)⟩,
    ⟨0x1b9, .pc32, "__malloc_context", 908⟩, ⟨0x1c6, .pc32, "__malloc_context", 908⟩,
    ⟨0x1cb, .plt32, "__malloc_alloc_meta", (-4)⟩, ⟨0x211, .pc32, "__malloc_context", 8⟩,
    ⟨0x21a, .pc32, "__malloc_context", 8⟩, ⟨0x227, .plt32, "__lock", (-4)⟩,
    ⟨0x230, .pc32, "__malloc_context", 844⟩, ⟨0x25e, .plt32, "__unlock", (-4)⟩,
    ⟨0x269, .plt32, "__munmap", (-4)⟩, ⟨0x27a, .plt32, "__lock", (-4)⟩,
    ⟨0x2ca, .pc32, "debruijn32.0@4138c0", (-4)⟩, ⟨0x2d0, .pc32, "__malloc_context", 8⟩,
    ⟨0x2f3, .plt32, "__unlock", (-4)⟩, ⟨0x321, .plt32, "__unlock", (-4)⟩,
    ⟨0x332, .pc32, "__malloc_size_classes", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0xa (.node 0xe (.node 0x14 (.node 0x38 (.node 0x68 (.node 0xe3
    (.node 0x1e5 (.node 0x3cf .nil .nil) .nil) (.node 0x2f7 .nil .nil)) (.node 0x163 (.node 0x279
    (.node 0x42e .nil .nil) .nil) (.node 0x373 .nil .nil))) (.node 0xa0 (.node 0x121 (.node 0x238
    (.node 0x401 .nil .nil) .nil) (.node 0x33a .nil .nil)) (.node 0x1a4 (.node 0x2bb .nil .nil)
    (.node 0x3a4 .nil .nil)))) (.node 0x55 (.node 0x83 (.node 0x101 (.node 0x215
    (.node 0x3eb .nil .nil) .nil) (.node 0x319 .nil .nil)) (.node 0x187 (.node 0x29c .nil .nil)
    (.node 0x38a .nil .nil))) (.node 0xbc (.node 0x140 (.node 0x25a (.node 0x41b .nil .nil) .nil)
    (.node 0x355 .nil .nil)) (.node 0x1c4 (.node 0x2da .nil .nil) (.node 0x3b9 .nil .nil)))))
    (.node 0x24 (.node 0x48 (.node 0x72 (.node 0xf1 (.node 0x1fd (.node 0x3dd .nil .nil) .nil)
    (.node 0x308 .nil .nil)) (.node 0x175 (.node 0x28b (.node 0x439 .nil .nil) .nil)
    (.node 0x381 .nil .nil))) (.node 0xad (.node 0x131 (.node 0x24b (.node 0x40d .nil .nil) .nil)
    (.node 0x347 .nil .nil)) (.node 0x1b6 (.node 0x2c7 .nil .nil) (.node 0x3af .nil .nil))))
    (.node 0x5f (.node 0x94 (.node 0x10b (.node 0x226 (.node 0x3f9 .nil .nil) .nil)
    (.node 0x325 .nil .nil)) (.node 0x196 (.node 0x2ac .nil .nil) (.node 0x396 .nil .nil)))
    (.node 0xd2 (.node 0x14f (.node 0x268 (.node 0x427 .nil .nil) .nil) (.node 0x365 .nil .nil))
    (.node 0x1d5 (.node 0x2e7 .nil .nil) (.node 0x3c3 .nil .nil)))))) (.node 0x12 (.node 0x1b
    (.node 0x42 (.node 0x6d (.node 0xec (.node 0x1ef (.node 0x3d6 .nil .nil) .nil)
    (.node 0x2fe .nil .nil)) (.node 0x16d (.node 0x282 (.node 0x431 .nil .nil) .nil)
    (.node 0x37a .nil .nil))) (.node 0xa6 (.node 0x127 (.node 0x243 (.node 0x408 .nil .nil) .nil)
    (.node 0x341 .nil .nil)) (.node 0x1b2 (.node 0x2bf .nil .nil) (.node 0x3a9 .nil .nil))))
    (.node 0x5a (.node 0x8a (.node 0x105 (.node 0x21e (.node 0x3f3 .nil .nil) .nil)
    (.node 0x31d .nil .nil)) (.node 0x18e (.node 0x2a4 .nil .nil) (.node 0x390 .nil .nil)))
    (.node 0xc5 (.node 0x14a (.node 0x262 (.node 0x422 .nil .nil) .nil) (.node 0x35c .nil .nil))
    (.node 0x1cf (.node 0x2de .nil .nil) (.node 0x3be .nil .nil))))) (.node 0x31 (.node 0x51
    (.node 0x76 (.node 0xf6 (.node 0x20b (.node 0x3e3 .nil .nil) .nil) (.node 0x313 .nil .nil))
    (.node 0x17e (.node 0x293 (.node 0x442 .nil .nil) .nil) (.node 0x384 .nil .nil))) (.node 0xb2
    (.node 0x139 (.node 0x250 (.node 0x414 .nil .nil) .nil) (.node 0x34e .nil .nil)) (.node 0x1c0
    (.node 0x2d4 .nil .nil) (.node 0x3b3 .nil .nil)))) (.node 0x63 (.node 0x9a (.node 0x118
    (.node 0x22d (.node 0x3fd .nil .nil) .nil) (.node 0x32f .nil .nil)) (.node 0x19e
    (.node 0x2b5 .nil .nil) (.node 0x39d .nil .nil))) (.node 0xda (.node 0x15a (.node 0x272
    (.node 0x42a .nil .nil) .nil) (.node 0x36e .nil .nil)) (.node 0x1df (.node 0x2ef .nil .nil)
    (.node 0x3c9 .nil .nil))))))) (.node 0xc (.node 0x10 (.node 0x18 (.node 0x3c (.node 0x6a
    (.node 0xe9 (.node 0x1e8 (.node 0x3d3 .nil .nil) .nil) (.node 0x2fc .nil .nil)) (.node 0x168
    (.node 0x27e (.node 0x430 .nil .nil) .nil) (.node 0x377 .nil .nil))) (.node 0xa3 (.node 0x125
    (.node 0x240 (.node 0x404 .nil .nil) .nil) (.node 0x33d .nil .nil)) (.node 0x1ab
    (.node 0x2bd .nil .nil) (.node 0x3a7 .nil .nil)))) (.node 0x58 (.node 0x86 (.node 0x103
    (.node 0x218 (.node 0x3ef .nil .nil) .nil) (.node 0x31b .nil .nil)) (.node 0x189
    (.node 0x2a0 .nil .nil) (.node 0x38c .nil .nil))) (.node 0xc3 (.node 0x145 (.node 0x25d
    (.node 0x41e .nil .nil) .nil) (.node 0x359 .nil .nil)) (.node 0x1ca (.node 0x2dc .nil .nil)
    (.node 0x3bc .nil .nil))))) (.node 0x2b (.node 0x4f (.node 0x74 (.node 0xf3 (.node 0x203
    (.node 0x3e1 .nil .nil) .nil) (.node 0x30c .nil .nil)) (.node 0x17a (.node 0x28d
    (.node 0x43d .nil .nil) .nil) (.node 0x383 .nil .nil))) (.node 0xaf (.node 0x137 (.node 0x24e
    (.node 0x40f .nil .nil) .nil) (.node 0x34a .nil .nil)) (.node 0x1bd (.node 0x2ce .nil .nil)
    (.node 0x3b1 .nil .nil)))) (.node 0x61 (.node 0x96 (.node 0x110 (.node 0x22b
    (.node 0x3fb .nil .nil) .nil) (.node 0x32a .nil .nil)) (.node 0x19b (.node 0x2af .nil .nil)
    (.node 0x39a .nil .nil))) (.node 0xd7 (.node 0x155 (.node 0x26d (.node 0x428 .nil .nil) .nil)
    (.node 0x369 .nil .nil)) (.node 0x1db (.node 0x2ec .nil .nil) (.node 0x3c5 .nil .nil))))))
    (.node 0x13 (.node 0x21 (.node 0x44 (.node 0x6f (.node 0xee (.node 0x1f5
    (.node 0x3da .nil .nil) .nil) (.node 0x306 .nil .nil)) (.node 0x173 (.node 0x287
    (.node 0x434 .nil .nil) .nil) (.node 0x37d .nil .nil))) (.node 0xaa (.node 0x12d (.node 0x247
    (.node 0x40b .nil .nil) .nil) (.node 0x344 .nil .nil)) (.node 0x1b4 (.node 0x2c5 .nil .nil)
    (.node 0x3ac .nil .nil)))) (.node 0x5c (.node 0x91 (.node 0x108 (.node 0x223
    (.node 0x3f6 .nil .nil) .nil) (.node 0x320 .nil .nil)) (.node 0x193 (.node 0x2a7 .nil .nil)
    (.node 0x393 .nil .nil))) (.node 0xcb (.node 0x14c (.node 0x265 (.node 0x426 .nil .nil) .nil)
    (.node 0x361 .nil .nil)) (.node 0x1d2 (.node 0x2e4 .nil .nil) (.node 0x3c1 .nil .nil)))))
    (.node 0x35 (.node 0x53 (.node 0x7d (.node 0xf8 (.node 0x20f (.node 0x3e7 .nil .nil) .nil)
    (.node 0x317 .nil .nil)) (.node 0x181 (.node 0x297 .nil .nil) (.node 0x387 .nil .nil)))
    (.node 0xb5 (.node 0x13c (.node 0x255 (.node 0x417 .nil .nil) .nil) (.node 0x351 .nil .nil))
    (.node 0x1c2 (.node 0x2d8 .nil .nil) (.node 0x3b6 .nil .nil)))) (.node 0x66 (.node 0x9d
    (.node 0x11b (.node 0x234 (.node 0x3ff .nil .nil) .nil) (.node 0x336 .nil .nil)) (.node 0x1a2
    (.node 0x2b9 .nil .nil) (.node 0x3a0 .nil .nil))) (.node 0xe0 (.node 0x160 (.node 0x275
    (.node 0x42c .nil .nil) .nil) (.node 0x371 .nil .nil)) (.node 0x1e2 (.node 0x2f2 .nil .nil)
    (.node 0x3cc .nil .nil))))))))
  firsts := (.node 0x0 (.node 0xa (.node 0x12 (.node 0x35 (.node 0x48 (.node 0x8a
    (.node 0xf9 .nil .nil) .nil) (.node 0xb2 .nil .nil)) (.node 0x62 (.node 0x9c
    (.node 0x121 .nil .nil) .nil) (.node 0xcc .nil .nil))) (.node 0x40 (.node 0x58 (.node 0x93
    (.node 0x10d .nil .nil) .nil) (.node 0xc3 .nil .nil)) (.node 0x73 (.node 0xa5 .nil .nil)
    (.node 0xe4 .nil .nil)))) (.node 0x29 (.node 0x3a (.node 0x52 (.node 0x8d
    (.node 0xfc .nil .nil) .nil) (.node 0xbf .nil .nil)) (.node 0x6c (.node 0xa0 .nil .nil)
    (.node 0xdf .nil .nil))) (.node 0x44 (.node 0x60 (.node 0x97 (.node 0x116 .nil .nil) .nil)
    (.node 0xc9 .nil .nil)) (.node 0x79 (.node 0xab .nil .nil) (.node 0xe8 .nil .nil)))))
    (.node 0xd (.node 0x1e (.node 0x36 (.node 0x4f (.node 0x8c (.node 0xfa .nil .nil) .nil)
    (.node 0xbd .nil .nil)) (.node 0x64 (.node 0x9d .nil .nil) (.node 0xd3 .nil .nil)))
    (.node 0x42 (.node 0x5c (.node 0x95 (.node 0x113 .nil .nil) .nil) (.node 0xc7 .nil .nil))
    (.node 0x77 (.node 0xa7 .nil .nil) (.node 0xe5 .nil .nil)))) (.node 0x34 (.node 0x3e
    (.node 0x54 (.node 0x90 (.node 0x102 .nil .nil) .nil) (.node 0xc1 .nil .nil)) (.node 0x6f
    (.node 0xa2 .nil .nil) (.node 0xe2 .nil .nil))) (.node 0x46 (.node 0x61 (.node 0x99
    (.node 0x119 .nil .nil) .nil) (.node 0xcb .nil .nil)) (.node 0x7c (.node 0xad .nil .nil)
    (.node 0xf4 .nil .nil))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 3, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2] (.node [2, 2, 2, 2, 2, 2, 1]
    (.node [2, 3] (.node [0] .nil .nil) .nil) (.node [2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2] .nil .nil))
    (.node [2, 0] (.node [0] (.node [1, 2, 1, 2, 0] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2, 2, 2] .nil .nil))) (.node [4, 1] (.node [2, 2, 2, 1] (.node [2, 1]
    (.node [2, 2, 2, 1, 4, 1] .nil .nil) .nil) (.node [2, 2, 2, 0] .nil .nil)) (.node [2, 2, 2, 1]
    (.node [2, 0] .nil .nil) (.node [0] .nil .nil)))) (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]
    (.node [2, 2, 2, 1] (.node [3, 1] (.node [2, 2, 0] (.node [1, 2, 2, 1, 2, 1] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 2, 1] (.node [2, 0] .nil .nil)
    (.node [2, 2, 2] .nil .nil))) (.node [2, 1] (.node [3] (.node [2, 3]
    (.node [2, 2, 1] .nil .nil) .nil) (.node [2, 3] .nil .nil)) (.node [2, 2, 1]
    (.node [2, 1] .nil .nil) (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] .nil .nil)))))
    (.node [2, 2, 2, 3, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 1]
    (.node [2, 2, 1] (.node [0] (.node [2, 1] .nil .nil) .nil) (.node [2, 3] .nil .nil))
    (.node [2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 1, 3] .nil .nil)
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] .nil .nil))) (.node [2, 1] (.node [2, 2, 2, 0]
    (.node [2, 0] (.node [2, 2, 2] .nil .nil) .nil) (.node [2, 0] .nil .nil)) (.node [1, 3]
    (.node [2, 3, 2, 0] .nil .nil) (.node [2, 2, 1] .nil .nil)))) (.node [2] (.node [4, 1]
    (.node [2, 2, 1, 3] (.node [1, 2, 1] (.node [2, 2, 2, 1, 2, 2, 1, 2, 2, 3, 1] .nil .nil) .nil)
    (.node [3, 1] .nil .nil)) (.node [2, 2, 2, 1] (.node [2, 2, 1] .nil .nil)
    (.node [2, 1] .nil .nil))) (.node [2, 1] (.node [1] (.node [2, 2, 3]
    (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil) (.node [0] .nil .nil))
    (.node [1, 2, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 0] (.node [2, 2, 2, 3, 1] .nil .nil)
    (.node [2, 2, 2, 2, 1] .nil .nil))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffdb (.node 0x6dff81ffc0bf34 (.node 0x6dff81ffc0bf76
    (.node 0x6dff81ffc07f3c (.node 0x6dff81ffc0ff7f (.node 0x0 .nil .nil) .nil)
    (.node 0x6dff81ffc0cf73 .nil .nil)) (.node 0x6dff81ffc00fd6 (.node 0x6dff81ffc00fd6
    (.node 0x6dff81ffc00fd5 .nil .nil) .nil) (.node 0x6dff81ffc0be38 .nil .nil)))
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ef7b (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc00fd5 .nil .nil) .nil) (.node 0x6dff81ffc0be38 .nil .nil))
    (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x0 .nil .nil))))
    (.node 0x6dff81ffc0bf73 (.node 0x6dff81ffc05f7f (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc09ff5 .nil .nil) .nil)
    (.node 0x6dff81ffc0be38 .nil .nil)) (.node 0x6dff81ffc0bff7 (.node 0x6dff81ffc05f7b .nil .nil)
    (.node 0x6dff81ffc09ef3 .nil .nil))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc01fd7 .nil .nil) .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc07f7f (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc09ef7 .nil .nil))))) (.node 0x6dff81ffc0bff2 (.node 0x6dff81ffc0bf77
    (.node 0x6dff81ffc0bf7e (.node 0x6dff81ffc0ff7e (.node 0x6dff81ffc0fffa
    (.node 0x6dff81ffc09ff5 .nil .nil) .nil) (.node 0x6dff81ffc0ff7f .nil .nil))
    (.node 0x6dff81ffc0ecb9 (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc0be3c .nil .nil))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc07f77
    (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc00fd5 .nil .nil) .nil)
    (.node 0x6dff81ffc0ff78 .nil .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc09ef7 .nil .nil)))) (.node 0x6dff81ffc0bf76 (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc09ff1 .nil .nil) .nil)
    (.node 0x6dff81ffc0be38 .nil .nil)) (.node 0x6dff81ffc0bffe (.node 0x6dff81ffc0ff7e .nil .nil)
    (.node 0x6dff81ffc09ef7 .nil .nil))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc00fd7
    (.node 0x6c00807fc0f33f (.node 0x6dff81ffc00fd7 .nil .nil) .nil)
    (.node 0x6dff81ffc00fd6 .nil .nil)) (.node 0x6dff81ffc0cf7f (.node 0x6dff81ffc0ff7c .nil .nil)
    (.node 0x6dff81ffc09ff5 .nil .nil))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 289) (ForAllInputs (DataStorePre (π.pc code 289) (fun s => AddrMode.addr (.base 6 (.d8 0xfc)) s ((π.pc code 289) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 289) 2 (.base 6 (.d8 0xfc))) (Reg.operands [.gpr 2, .gpr 6] [])) #v[2, 6]
    (.letOp (n := 56) (.out (π.pc code 290) (movR32Imm32Effect (π.pc code 290) 5 1 0xffffffa0) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 290) (fun s => s.RIP = (π.pc code 290)) (movR32Imm32Effect (π.pc code 290) 5 1 0xffffffa0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 291) (ForAllInputs (DataStorePre (π.pc code 291) (fun s => AddrMode.addr (.base 6 (.d8 0xfb)) s ((π.pc code 291) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 291) (.base 6 (.d8 0xfb)) 0x0) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 292) (movzxR32M8Effect (π.pc code 292) 5 12 (.base 0 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 292) (ForAllInputs (DataLoadPre (π.pc code 292) (fun s => AddrMode.addr (.base 0 (.d8 0xfd)) s ((π.pc code 292) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 292) 5 12 (.base 0 (.d8 0xfd))) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 69, RegMap.args [(0, 0), (1, 56), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 281) (addR64Imm8Effect (π.pc code 281) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 281) (fun s => s.RIP = (π.pc code 281)) (addR64Imm8Effect (π.pc code 281) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 282) (popR64Effect (π.pc code 282) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 282) (popR64Effect (π.pc code 282) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 282) (ForAllInputs (DataPopPre (π.pc code 282))) (popR64Effect (π.pc code 282) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 283) (popR64Effect (π.pc code 283) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 283) (popR64Effect (π.pc code 283) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 283) (ForAllInputs (DataPopPre (π.pc code 283))) (popR64Effect (π.pc code 283) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 284) (popR64Effect (π.pc code 284) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 284) (popR64Effect (π.pc code 284) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 284) (ForAllInputs (DataPopPre (π.pc code 284))) (popR64Effect (π.pc code 284) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 285) (popR64Effect (π.pc code 285) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 285) (popR64Effect (π.pc code 285) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 285) (ForAllInputs (DataPopPre (π.pc code 285))) (popR64Effect (π.pc code 285) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 286) (popR64Effect (π.pc code 286) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 286) (popR64Effect (π.pc code 286) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 286) (ForAllInputs (DataPopPre (π.pc code 286))) (popR64Effect (π.pc code 286) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 287) (popR64Effect (π.pc code 287) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 287) (popR64Effect (π.pc code 287) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 287) (ForAllInputs (DataPopPre (π.pc code 287))) (popR64Effect (π.pc code 287) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 288) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 288) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 288) (ForAllInputs (DataRetPre (π.pc code 288))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 278) (andR32Imm8Effect (π.pc code 278) 4 12 0x1f) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 278) (fun s => s.RIP = (π.pc code 278)) (andR32Imm8Effect (π.pc code 278) 4 12 0x1f) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 279) (addR32R32Effect (π.pc code 279) 3 12 1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 1] []) (.reg (.gpr 12))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 279) (fun s => s.RIP = (π.pc code 279)) (addR32R32Effect (π.pc code 279) 3 12 1) (Reg.operands [.gpr 12, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 59) (.exec (π.pc code 280) (ForAllInputs (DataStorePre (π.pc code 280) (fun s => AddrMode.addr (.base 0 (.d8 0xfd)) s ((π.pc code 280) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 280) 4 12 (.base 0 (.d8 0xfd))) (Reg.operands [.gpr 12, .gpr 0] [])) #v[57, 0]
    (.terminate (.br ⟨.local 70, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b68 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 275) (movR32R32Effect (π.pc code 275) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 275) (fun s => s.RIP = (π.pc code 275)) (movR32R32Effect (π.pc code 275) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 276) (movzxR32M8Effect (π.pc code 276) 5 12 (.base 0 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 276) (ForAllInputs (DataLoadPre (π.pc code 276) (fun s => AddrMode.addr (.base 0 (.d8 0xfd)) s ((π.pc code 276) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 276) 5 12 (.base 0 (.d8 0xfd))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 277) (shlR32Effect (π.pc code 277) 3 1 5) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 277) (fun s => s.RIP = (π.pc code 277)) (shlR32Effect (π.pc code 277) 3 1 5) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 69, RegMap.args [(0, 0), (1, 59), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 269) (movR32R32Effect (π.pc code 269) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 269) (fun s => s.RIP = (π.pc code 269)) (movR32R32Effect (π.pc code 269) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 270) (negR32Effect (π.pc code 270) 2 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 270) (fun s => s.RIP = (π.pc code 270)) (negR32Effect (π.pc code 270) 2 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 271) (movsxdR64R32Effect (π.pc code 271) 3 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 271) (fun s => s.RIP = (π.pc code 271)) (movsxdR64R32Effect (π.pc code 271) 3 1 1) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 272) (ForAllInputs (DataStorePre (π.pc code 272) (fun s => AddrMode.addr (.sib 6 (some 1) 0 .none) s ((π.pc code 272) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 272) (.sib 6 (some 1) 0 .none) 0x0) (Reg.operands [.gpr 6, .gpr 1] [])) #v[6, 59]
    (.letOp (n := 62) (.out (π.pc code 273) (cmpR32Imm8Effect (π.pc code 273) 3 2 0x4) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 63) (.out (π.pc code 273) (cmpR32Imm8Effect (π.pc code 273) 3 2 0x4) (EffectPart.reads (.flag .SF) [.gpr 2] []) (.flag .SF)) #v[2]
    (.letOp (n := 64) (.out (π.pc code 273) (cmpR32Imm8Effect (π.pc code 273) 3 2 0x4) (EffectPart.reads (.flag .OF) [.gpr 2] []) (.flag .OF)) #v[2]
    (.letOp (n := 65) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (cmpR32Imm8Effect (π.pc code 273) 3 2 0x4) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 66) (.pure (condOp 15)) #v[62, 63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 71, RegMap.args [(0, 0), (1, 59), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 68, RegMap.args [(0, 0), (1, 59), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 258) (movR64R64Effect (π.pc code 258) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 258) (fun s => s.RIP = (π.pc code 258)) (movR64R64Effect (π.pc code 258) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 259) (subR64M64Effect (π.pc code 259) 2 (.base 15 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 15] []) (.reg (.gpr 2))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 259) (ForAllInputs (DataLoadPre (π.pc code 259) (fun s => AddrMode.addr (.base 15 (.d8 0x10)) s ((π.pc code 259) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 259) 2 (.base 15 (.d8 0x10))) (Reg.operands [.gpr 2, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.out (π.pc code 260) (xorR32R32Effect (π.pc code 260) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (xorR32R32Effect (π.pc code 260) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 261) (ForAllInputs (DataStorePre (π.pc code 261) (fun s => AddrMode.addr (.base 0 (.d8 0xfd)) s ((π.pc code 261) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 261) 4 12 (.base 0 (.d8 0xfd))) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 0]
    (.letOp (n := 62) (.out (π.pc code 262) (subR64Imm8Effect (π.pc code 262) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (subR64Imm8Effect (π.pc code 262) 2 0x10) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 64) (.out (π.pc code 263) (shrR64Effect (π.pc code 263) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 263) (fun s => s.RIP = (π.pc code 263)) (shrR64Effect (π.pc code 263) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 264) (ForAllInputs (DataStorePre (π.pc code 264) (fun s => AddrMode.addr (.base 0 (.d8 0xfe)) s ((π.pc code 264) + BitVec.ofNat 64 4)) 2)) (movM16R16Effect (π.pc code 264) 4 2 (.base 0 (.d8 0xfe))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[64, 0]
    (.letOp (n := 67) (.out (π.pc code 265) (movR64R64Effect (π.pc code 265) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 68) (.exec (π.pc code 265) (fun s => s.RIP = (π.pc code 265)) (movR64R64Effect (π.pc code 265) 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 69) (.out (π.pc code 266) (subR64R64Effect (π.pc code 266) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[67, 0]
    (.letOp (n := 70) (.exec (π.pc code 266) (fun s => s.RIP = (π.pc code 266)) (subR64R64Effect (π.pc code 266) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[67, 0]
    (.letOp (n := 71) (.out (π.pc code 267) (subR32R32Effect (π.pc code 267) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 5] []) (.reg (.gpr 2))) #v[69, 5]
    (.letOp (n := 72) (.out (π.pc code 267) (subR32R32Effect (π.pc code 267) 2 2 5) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 5] []) (.flag .ZF)) #v[69, 5]
    (.letOp (n := 73) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (subR32R32Effect (π.pc code 267) 2 2 5) (Reg.operands [.gpr 2, .gpr 5] [])) #v[69, 5]
    (.letOp (n := 74) (.pure (condOp 4)) #v[72]
    (.terminate (.condBr (Fin.last 74) ⟨.local 69, RegMap.args [(0, 0), (1, 59), (2, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ ⟨.local 67, RegMap.args [(0, 0), (1, 59), (2, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 252) (ForAllInputs (DataStorePre (π.pc code 252) (fun s => AddrMode.addr (.base 0 (.d8 0xfe)) s ((π.pc code 252) + BitVec.ofNat 64 4)) 2)) (movM16R16Effect (π.pc code 252) 4 2 (.base 0 (.d8 0xfe))) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 0]
    (.letOp (n := 56) (.out (π.pc code 253) (shlR32Effect (π.pc code 253) 3 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 253) (fun s => s.RIP = (π.pc code 253)) (shlR32Effect (π.pc code 253) 3 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2]
    (.letOp (n := 58) (.out (π.pc code 254) (movsxdR64R32Effect (π.pc code 254) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[56]
    (.letOp (n := 59) (.exec (π.pc code 254) (fun s => s.RIP = (π.pc code 254)) (movsxdR64R32Effect (π.pc code 254) 3 2 2) (Reg.operands [.gpr 2] [])) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 255) (ForAllInputs (DataStorePre (π.pc code 255) (fun s => AddrMode.addr (.base 0 (.d8 0xfd)) s ((π.pc code 255) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 255) (.base 0 (.d8 0xfd)) 0xe0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 256) (addR64R64Effect (π.pc code 256) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 58]
    (.letOp (n := 62) (.exec (π.pc code 256) (fun s => s.RIP = (π.pc code 256)) (addR64R64Effect (π.pc code 256) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 58]
    (.letOp (n := 63) (.exec (π.pc code 257) (ForAllInputs (DataStorePre (π.pc code 257) (fun s => AddrMode.addr (.base 0 (.d8 0xfc)) s ((π.pc code 257) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 257) (.base 0 (.d8 0xfc)) 0x0) (Reg.operands [.gpr 0] [])) #v[61]
    (.terminate (.br ⟨.local 66, RegMap.args [(0, 61), (2, 58), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 250) (testR32R32Effect (π.pc code 250) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 250) (fun s => s.RIP = (π.pc code 250)) (testR32R32Effect (π.pc code 250) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 66, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 65, RegMap.args [(0, 0), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b63 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 63)) 55⟩ { target := .local 63, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 244) (subR32R32Effect (π.pc code 244) 2 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7] []) (.reg (.gpr 2))) #v[2, 7]
    (.letOp (n := 56) (.exec (π.pc code 244) (fun s => s.RIP = (π.pc code 244)) (subR32R32Effect (π.pc code 244) 2 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[2, 7]
    (.letOp (n := 57) (.out (π.pc code 245) (subR32Imm8Effect (π.pc code 245) 3 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 245) (fun s => s.RIP = (π.pc code 245)) (subR32Imm8Effect (π.pc code 245) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 246) (movsxdR64R32Effect (π.pc code 246) 3 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 246) (fun s => s.RIP = (π.pc code 246)) (movsxdR64R32Effect (π.pc code 246) 3 1 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 247) (cmpR64R64Effect (π.pc code 247) 7 1) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 1] []) (.flag .CF)) #v[7, 59]
    (.letOp (n := 62) (.exec (π.pc code 247) (fun s => s.RIP = (π.pc code 247)) (cmpR64R64Effect (π.pc code 247) 7 1) (Reg.operands [.gpr 7, .gpr 1] [])) #v[7, 59]
    (.letOp (n := 63) (.pure (condOp 3)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 64, RegMap.args [(0, 0), (1, 59), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 63, RegMap.args [(0, 0), (1, 59), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 232) (shrR64Effect (π.pc code 232) 4 1 5) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 232) (fun s => s.RIP = (π.pc code 232)) (shrR64Effect (π.pc code 232) 4 1 5) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 233) (orR64R64Effect (π.pc code 233) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 7] []) (.reg (.gpr 1))) #v[55, 7]
    (.letOp (n := 58) (.exec (π.pc code 233) (fun s => s.RIP = (π.pc code 233)) (orR64R64Effect (π.pc code 233) 1 7) (Reg.operands [.gpr 1, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 59) (.out (π.pc code 234) (movR64R64Effect (π.pc code 234) 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 1] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (movR64R64Effect (π.pc code 234) 8 1) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 235) (shrR64Effect (π.pc code 235) 4 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 235) (fun s => s.RIP = (π.pc code 235)) (shrR64Effect (π.pc code 235) 4 8 2) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 236) (orR64R64Effect (π.pc code 236) 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 8] []) (.reg (.gpr 1))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 236) (fun s => s.RIP = (π.pc code 236)) (orR64R64Effect (π.pc code 236) 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 237) (movR64R64Effect (π.pc code 237) 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 1] []) (.reg (.gpr 8))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (movR64R64Effect (π.pc code 237) 8 1) (Reg.operands [.gpr 1] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 238) (shrR64Effect (π.pc code 238) 4 8 4) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 238) (fun s => s.RIP = (π.pc code 238)) (shrR64Effect (π.pc code 238) 4 8 4) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 239) (orR64R64Effect (π.pc code 239) 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 8] []) (.reg (.gpr 1))) #v[63, 67]
    (.letOp (n := 70) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (orR64R64Effect (π.pc code 239) 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[63, 67]
    (.letOp (n := 71) (.out (π.pc code 240) (andR32R32Effect (π.pc code 240) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[2, 69]
    (.letOp (n := 72) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (andR32R32Effect (π.pc code 240) 2 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[2, 69]
    (.letOp (n := 73) (.out (π.pc code 241) (movsxdR64R32Effect (π.pc code 241) 3 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (movsxdR64R32Effect (π.pc code 241) 3 1 2) (Reg.operands [.gpr 2] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 242) (cmpR64R64Effect (π.pc code 242) 7 1) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 1] []) (.flag .CF)) #v[7, 73]
    (.letOp (n := 76) (.exec (π.pc code 242) (fun s => s.RIP = (π.pc code 242)) (cmpR64R64Effect (π.pc code 242) 7 1) (Reg.operands [.gpr 7, .gpr 1] [])) #v[7, 73]
    (.letOp (n := 77) (.pure (condOp 3)) #v[75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 64, RegMap.args [(0, 0), (1, 73), (2, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 67), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (16, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 62, RegMap.args [(0, 0), (1, 73), (2, 71), (4, 4), (5, 5), (6, 6), (7, 7), (8, 67), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (16, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 229) (movsxdR64R32Effect (π.pc code 229) 3 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2] []) (.reg (.gpr 8))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 229) (fun s => s.RIP = (π.pc code 229)) (movsxdR64R32Effect (π.pc code 229) 3 8 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 230) (cmpR64R64Effect (π.pc code 230) 7 8) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 8] []) (.flag .CF)) #v[7, 55]
    (.letOp (n := 58) (.exec (π.pc code 230) (fun s => s.RIP = (π.pc code 230)) (cmpR64R64Effect (π.pc code 230) 7 8) (Reg.operands [.gpr 7, .gpr 8] [])) #v[7, 55]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 64, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 61, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b59 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 59)) 55⟩ { target := .local 59, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 226) (cmpM8Imm8Effect (π.pc code 226) 4 (.base 0 (.d8 0xfc)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 226) (ForAllInputs (DataLoadPre (π.pc code 226) (fun s => AddrMode.addr (.base 0 (.d8 0xfc)) s ((π.pc code 226) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 226) 4 (.base 0 (.d8 0xfc)) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 60, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 59, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 223) (movzxR32M16Effect (π.pc code 223) 4 2 (.base 0 (.d8 0xfe))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 223) (ForAllInputs (DataLoadPre (π.pc code 223) (fun s => AddrMode.addr (.base 0 (.d8 0xfe)) s ((π.pc code 223) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 223) 4 2 (.base 0 (.d8 0xfe))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 224) (addR32Imm8Effect (π.pc code 224) 3 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 224) (fun s => s.RIP = (π.pc code 224)) (addR32Imm8Effect (π.pc code 224) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 225) (movzxR32R8Effect (π.pc code 225) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 225) (fun s => s.RIP = (π.pc code 225)) (movzxR32R8Effect (π.pc code 225) 3 2 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.terminate (.br ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 211) (movR64R64Effect (π.pc code 211) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 211) (fun s => s.RIP = (π.pc code 211)) (movR64R64Effect (π.pc code 211) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 212) (imulR64R64Effect (π.pc code 212) 4 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 2] []) (.reg (.gpr 13))) #v[13, 2]
    (.letOp (n := 58) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (imulR64R64Effect (π.pc code 212) 4 13 2) (Reg.operands [.gpr 13, .gpr 2] [])) #v[13, 2]
    (.letOp (n := 59) (.out (π.pc code 213) (subR64R64Effect (π.pc code 213) 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 5] []) (.reg (.gpr 0))) #v[55, 5]
    (.letOp (n := 60) (.exec (π.pc code 213) (fun s => s.RIP = (π.pc code 213)) (subR64R64Effect (π.pc code 213) 0 5) (Reg.operands [.gpr 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 61) (.out (π.pc code 214) (leaR64Effect (π.pc code 214) 1 (.base 0 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (leaR64Effect (π.pc code 214) 1 (.base 0 (.d8 0xfc))) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 215) (movR64M64Effect (π.pc code 215) 0 (.base 15 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 64) (.exec (π.pc code 215) (ForAllInputs (DataLoadPre (π.pc code 215) (fun s => AddrMode.addr (.base 15 (.d8 0x10)) s ((π.pc code 215) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 215) 0 (.base 15 (.d8 0x10))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 65) (.out (π.pc code 216) (movR64R64Effect (π.pc code 216) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (movR64R64Effect (π.pc code 216) 7 1) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 217) (leaR64Effect (π.pc code 217) 0 (.sib 0 (some 13) 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 13] []) (.reg (.gpr 0))) #v[63, 57]
    (.letOp (n := 68) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (leaR64Effect (π.pc code 217) 0 (.sib 0 (some 13) 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[63, 57]
    (.letOp (n := 69) (.out (π.pc code 218) (shrR64Effect (π.pc code 218) 4 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 218) (fun s => s.RIP = (π.pc code 218)) (shrR64Effect (π.pc code 218) 4 7 4) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65]
    (.letOp (n := 71) (.out (π.pc code 219) (cmpM8Imm8Effect (π.pc code 219) 4 (.base 0 (.d8 0xfd)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 219) (ForAllInputs (DataLoadPre (π.pc code 219) (fun s => AddrMode.addr (.base 0 (.d8 0xfd)) s ((π.pc code 219) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 219) 4 (.base 0 (.d8 0xfd)) 0x0) (Reg.operands [.gpr 0] [])) #v[67]
    (.letOp (n := 73) (.out (π.pc code 220) (leaR64Effect (π.pc code 220) 6 (.sib 0 (some 2) 0 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0, .gpr 2] []) (.reg (.gpr 6))) #v[67, 2]
    (.letOp (n := 74) (.exec (π.pc code 220) (fun s => s.RIP = (π.pc code 220)) (leaR64Effect (π.pc code 220) 6 (.sib 0 (some 2) 0 (.d8 0xfc))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[67, 2]
    (.letOp (n := 75) (.out (π.pc code 221) (movzxR32R8Effect (π.pc code 221) 3 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 76) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (movzxR32R8Effect (π.pc code 221) 3 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 77) (.pure (condOp 4)) #v[71]
    (.terminate (.condBr (Fin.last 77) ⟨.local 58, RegMap.args [(0, 67), (1, 61), (2, 75), (3, 3), (4, 4), (5, 5), (6, 73), (7, 69), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 57, RegMap.args [(0, 67), (1, 61), (2, 75), (3, 3), (4, 4), (5, 5), (6, 73), (7, 69), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 204) (movzxR32M16Effect (π.pc code 204) 5 0 (.base 15 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 204) (ForAllInputs (DataLoadPre (π.pc code 204) (fun s => AddrMode.addr (.base 15 (.d8 0x20)) s ((π.pc code 204) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 204) 5 0 (.base 15 (.d8 0x20))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 205) (leaR64Effect (π.pc code 205) 2 (.rip (π.rel32 code 25))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (leaR64Effect (π.pc code 205) 2 (.rip (π.rel32 code 25))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 206) (shrR16Effect (π.pc code 206) 4 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 206) (fun s => s.RIP = (π.pc code 206)) (shrR16Effect (π.pc code 206) 4 0 6) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 207) (andR32Imm8Effect (π.pc code 207) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (andR32Imm8Effect (π.pc code 207) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 208) (movzxR32M16Effect (π.pc code 208) 4 2 (.sib 2 (some 0) 1 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 208) (ForAllInputs (DataLoadPre (π.pc code 208) (fun s => AddrMode.addr (.sib 2 (some 0) 1 .none) s ((π.pc code 208) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 208) 4 2 (.sib 2 (some 0) 1 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 209) (shlR32Effect (π.pc code 209) 3 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (shlR32Effect (π.pc code 209) 3 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 210) (movsxdR64R32Effect (π.pc code 210) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (movsxdR64R32Effect (π.pc code 210) 3 2 2) (Reg.operands [.gpr 2] [])) #v[65]
    (.terminate (.br ⟨.local 56, RegMap.args [(0, 61), (2, 67), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b54 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 23, RegMap.args (entryMap (live 54)) 55⟩)

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 201) (movR64R64Effect (π.pc code 201) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (movR64R64Effect (π.pc code 201) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 202) (callEffect (fun _ => (π.sym "__unlock")) (π.pc code 203)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 202) (ForAllInputs (DataPushPre (π.pc code 202))) (callEffect (fun _ => (π.sym "__unlock")) (π.pc code 203)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 203⟩) #v[]
    (.terminate (.call ⟨.fn "__unlock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 54, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 199) (movR32R32Effect (π.pc code 199) 2 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (movR32R32Effect (π.pc code 199) 2 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 46, RegMap.args [(2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 195) (movR64M64Effect (π.pc code 195) 2 (.base 15 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 195) (ForAllInputs (DataLoadPre (π.pc code 195) (fun s => AddrMode.addr (.base 15 (.d8 0x20)) s ((π.pc code 195) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 195) 2 (.base 15 (.d8 0x20))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 196) (andR64Imm32Effect (π.pc code 196) 2 0xfffff000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (andR64Imm32Effect (π.pc code 196) 2 0xfffff000) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 197) (subR64Imm8Effect (π.pc code 197) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (subR64Imm8Effect (π.pc code 197) 2 0x10) (Reg.operands [.gpr 2] [])) #v[57]
    (.terminate (.br ⟨.local 56, RegMap.args [(2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 193) (cmpMImm32Effect (π.pc code 193) 8 64 (.base 15 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .CF) [.gpr 15] []) (.flag .CF)) #v[15]
    (.letOp (n := 56) (.out (π.pc code 193) (cmpMImm32Effect (π.pc code 193) 8 64 (.base 15 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 193) (ForAllInputs (DataLoadPre (π.pc code 193) (fun s => AddrMode.addr (.base 15 (.d8 0x20)) s ((π.pc code 193) + BitVec.ofNat 64 8)) 8)) (cmpMImm32Effect (π.pc code 193) 8 64 (.base 15 (.d8 0x20)) 0xfff) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 55, RegMap.args [(3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 51, RegMap.args [(3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 191) (testM8Imm8Effect (π.pc code 191) 5 (.base 15 (.d8 0x20)) 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 191) (ForAllInputs (DataLoadPre (π.pc code 191) (fun s => AddrMode.addr (.base 15 (.d8 0x20)) s ((π.pc code 191) + BitVec.ofNat 64 5)) 1)) (testM8Imm8Effect (π.pc code 191) 5 (.base 15 (.d8 0x20)) 0x1f) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 55, RegMap.args [(3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 50, RegMap.args [(3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 189) (movR64R64Effect (π.pc code 189) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (movR64R64Effect (π.pc code 189) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 190) (callEffect (fun _ => (π.sym "__unlock")) (π.pc code 191)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 190) (ForAllInputs (DataPushPre (π.pc code 190))) (callEffect (fun _ => (π.sym "__unlock")) (π.pc code 191)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 191⟩) #v[]
    (.terminate (.call ⟨.fn "__unlock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 49, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 178) (subR32R32Effect (π.pc code 178) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[0, 1]
    (.letOp (n := 56) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (subR32R32Effect (π.pc code 178) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 1]
    (.letOp (n := 57) (.out (π.pc code 179) (leaR64Effect (π.pc code 179) 2 (.rip (π.rel32 code 21))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (leaR64Effect (π.pc code 179) 2 (.rip (π.rel32 code 21))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 180) (movR32M32LowEffect (π.pc code 180) 3 (.rip (π.rel32 code 22))) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 180) (ForAllInputs (DataLoadPre (π.pc code 180) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 180) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 180) 3 (.rip (π.rel32 code 22))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 181) (ForAllInputs (DataStorePre (π.pc code 181) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 181) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 181) 0 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 62) (.out (π.pc code 182) (movR32R32Effect (π.pc code 182) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 63) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (movR32R32Effect (π.pc code 182) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 64) (.out (π.pc code 183) (negR32Effect (π.pc code 183) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (negR32Effect (π.pc code 183) 2 0) (Reg.operands [.gpr 0] [])) #v[62]
    (.letOp (n := 66) (.out (π.pc code 184) (andR32R32Effect (π.pc code 184) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[64, 1]
    (.letOp (n := 67) (.exec (π.pc code 184) (fun s => s.RIP = (π.pc code 184)) (andR32R32Effect (π.pc code 184) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[64, 1]
    (.letOp (n := 68) (.out (π.pc code 185) (imulR32R32Imm32Effect (π.pc code 185) 6 0 0 0x76be629) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[66]
    (.letOp (n := 69) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (imulR32R32Imm32Effect (π.pc code 185) 6 0 0 0x76be629) (Reg.operands [.gpr 0] [])) #v[66]
    (.letOp (n := 70) (.out (π.pc code 186) (shrR32Effect (π.pc code 186) 3 0 27) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[68]
    (.letOp (n := 71) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (shrR32Effect (π.pc code 186) 3 0 27) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[68]
    (.letOp (n := 72) (.out (π.pc code 187) (movsxR64M8Effect (π.pc code 187) 5 13 (.sib 2 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2, .gpr 0] []) (.reg (.gpr 13))) #v[57, 70]
    (.letOp (n := 73) (.exec (π.pc code 187) (ForAllInputs (DataLoadPre (π.pc code 187) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 187) + BitVec.ofNat 64 5)) 1)) (movsxR64M8Effect (π.pc code 187) 5 13 (.sib 2 (some 0) 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 70]
    (.letOp (n := 74) (.out (π.pc code 188) (movR64R64Effect (π.pc code 188) 12 13) (EffectPart.reads (.reg (.gpr 12)) [.gpr 13] []) (.reg (.gpr 12))) #v[72]
    (.letOp (n := 75) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (movR64R64Effect (π.pc code 188) 12 13) (Reg.operands [.gpr 13] [])) #v[72]
    (.terminate (.br ⟨.local 48, RegMap.args [(0, 70), (1, 1), (2, 57), (3, 59), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 74), (13, 72), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 173) (movR32M32Effect (π.pc code 173) 0 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 173) (ForAllInputs (DataLoadPre (π.pc code 173) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 173) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 173) 0 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 174) (movR32R32Effect (π.pc code 174) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (movR32R32Effect (π.pc code 174) 2 1 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 175) (negR32Effect (π.pc code 175) 2 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (negR32Effect (π.pc code 175) 2 1) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 176) (andR32R32Effect (π.pc code 176) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[59, 55]
    (.letOp (n := 62) (.out (π.pc code 176) (andR32R32Effect (π.pc code 176) 2 1 0) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 0] []) (.flag .ZF)) #v[59, 55]
    (.letOp (n := 63) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (andR32R32Effect (π.pc code 176) 2 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[59, 55]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 18, RegMap.args [(0, 55), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 47, RegMap.args [(0, 55), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 171) (testR64R64Effect (π.pc code 171) 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 56) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (testR64R64Effect (π.pc code 171) 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 167) (addR64Imm8Effect (π.pc code 167) 1 0x3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (addR64Imm8Effect (π.pc code 167) 1 0x3) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 168) (cmpR64Imm8Effect (π.pc code 168) 1 0xc) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 168) (cmpR64Imm8Effect (π.pc code 168) 1 0xc) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (cmpR64Imm8Effect (π.pc code 168) 1 0xc) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 169) (atFlags (condHolds 6) (cmovR32R32Effect (π.pc code 169) 3 2 6)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 2))) #v[2, 6, 57, 58]
    (.letOp (n := 61) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (atFlags (condHolds 6) (cmovR32R32Effect (π.pc code 169) 3 2 6)) (Reg.operands [.gpr 2, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[2, 6, 57, 58]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 0), (1, 55), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 165) (addR64Imm8Effect (π.pc code 165) 1 0x3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (addR64Imm8Effect (π.pc code 165) 1 0x3) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 162) (movR32M32Effect (π.pc code 162) 0 (.base 15 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 162) (ForAllInputs (DataLoadPre (π.pc code 162) (fun s => AddrMode.addr (.base 15 (.d8 0x1c)) s ((π.pc code 162) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 162) 0 (.base 15 (.d8 0x1c))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 163) (testR32R32Effect (π.pc code 163) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (testR32R32Effect (π.pc code 163) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 17, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 43, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 160) (movR32M32LowEffect (π.pc code 160) 2 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 160) (ForAllInputs (DataLoadPre (π.pc code 160) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 160) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 160) 2 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 157) (movR64R64Effect (π.pc code 157) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (movR64R64Effect (π.pc code 157) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.exec (π.pc code 158) (ForAllInputs (DataStorePre (π.pc code 158) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 158) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 158) 2 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 58) (.out (π.pc code 159) (callEffect (fun _ => (π.sym "__lock")) (π.pc code 160)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 159) (ForAllInputs (DataPushPre (π.pc code 159))) (callEffect (fun _ => (π.sym "__lock")) (π.pc code 160)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 160⟩) #v[]
    (.terminate (.call ⟨.fn "__lock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 41, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b39 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 23, RegMap.args (entryMap (live 39)) 55⟩)

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 153) (movR64R64Effect (π.pc code 153) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (movR64R64Effect (π.pc code 153) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 154) (movR64R64Effect (π.pc code 154) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (movR64R64Effect (π.pc code 154) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 155) (callEffect (fun _ => (π.sym "__munmap")) (π.pc code 156)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 155) (ForAllInputs (DataPushPre (π.pc code 155))) (callEffect (fun _ => (π.sym "__munmap")) (π.pc code 156)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 156⟩) #v[]
    (.terminate (.call ⟨.fn "__munmap", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 39, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 151) (movR64R64Effect (π.pc code 151) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (movR64R64Effect (π.pc code 151) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 152) (callEffect (fun _ => (π.sym "__unlock")) (π.pc code 153)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 152) (ForAllInputs (DataPushPre (π.pc code 152))) (callEffect (fun _ => (π.sym "__unlock")) (π.pc code 153)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 153⟩) #v[]
    (.terminate (.call ⟨.fn "__unlock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 38, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 149) (movR32Imm32Effect (π.pc code 149) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (movR32Imm32Effect (π.pc code 149) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 147) (cmpR64R64Effect (π.pc code 147) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 0]
    (.letOp (n := 56) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (cmpR64R64Effect (π.pc code 147) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 36, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 144) (ForAllInputs (DataStorePre (π.pc code 144) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 144) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 144) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 145) (addR64Imm8Effect (π.pc code 145) 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (addR64Imm8Effect (π.pc code 145) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 146) (ForAllInputs (DataStorePre (π.pc code 146) (fun s => AddrMode.addr (.base 0 (.d8 0xff)) s ((π.pc code 146) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 146) (.base 0 (.d8 0xff)) 0x0) (Reg.operands [.gpr 0] [])) #v[56]
    (.terminate (.br ⟨.local 35, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 141) (leaR64Effect (π.pc code 141) 0 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (leaR64Effect (π.pc code 141) 0 (.rip (π.rel32 code 17))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 142) (leaR64Effect (π.pc code 142) 2 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (leaR64Effect (π.pc code 142) 2 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 35, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b32 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 27, RegMap.args (entryMap (live 32)) 55⟩)

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 138) (movR64R64Effect (π.pc code 138) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (movR64R64Effect (π.pc code 138) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 139) (callEffect (fun _ => (π.sym "__lock")) (π.pc code 140)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 139) (ForAllInputs (DataPushPre (π.pc code 139))) (callEffect (fun _ => (π.sym "__lock")) (π.pc code 140)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 140⟩) #v[]
    (.terminate (.call ⟨.fn "__lock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 32, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 124) (ForAllInputs (DataStorePre (π.pc code 124) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 124) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 124) 3 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 56) (.out (π.pc code 125) (xorR32R32Effect (π.pc code 125) 3 12 12) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (xorR32R32Effect (π.pc code 125) 3 12 12) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 126) (xorR32R32Effect (π.pc code 126) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (xorR32R32Effect (π.pc code 126) 3 13 13) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 127) (ForAllInputs (DataStorePre (π.pc code 127) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 127) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 127) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 61) (.out (π.pc code 128) (leaR64Effect (π.pc code 128) 0 (.base 5 (.d32 0x1013))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (leaR64Effect (π.pc code 128) 0 (.base 5 (.d32 0x1013))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 63) (.out (π.pc code 129) (andRaxImm32Effect (π.pc code 129) 0xfffff000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (andRaxImm32Effect (π.pc code 129) 0xfffff000) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 130) (ForAllInputs (DataStorePre (π.pc code 130) (fun s => AddrMode.addr (.base 15 (.d8 0x1c)) s ((π.pc code 130) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 130) 8 (.base 15 (.d8 0x1c)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 66) (.out (π.pc code 131) (orRaxImm32Effect (π.pc code 131) 0xfe0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (orRaxImm32Effect (π.pc code 131) 0xfe0) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 132) (ForAllInputs (DataStorePre (π.pc code 132) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 132) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 132) 8 (.base 15 (.d8 0x18)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 69) (.exec (π.pc code 133) (ForAllInputs (DataStorePre (π.pc code 133) (fun s => AddrMode.addr (.base 15 (.d8 0x20)) s ((π.pc code 133) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 133) 0 (.base 15 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[66, 15]
    (.letOp (n := 70) (.out (π.pc code 134) (movR32M32LowEffect (π.pc code 134) 0 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 71) (.exec (π.pc code 134) (ForAllInputs (DataLoadPre (π.pc code 134) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 134) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 134) 0 (.rip (π.rel32 code 14))) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.out (π.pc code 135) (leaR32Effect (π.pc code 135) 3 3 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[70]
    (.letOp (n := 73) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (leaR32Effect (π.pc code 135) 3 3 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 136) (ForAllInputs (DataStorePre (π.pc code 136) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 136) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 136) 3 (.rip (π.rel32 code 15))) (Reg.operands [.gpr 3] [])) #v[72]
    (.terminate (.br ⟨.local 48, RegMap.args [(0, 70), (1, 1), (2, 2), (3, 72), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 56), (13, 58), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 121) (movR64R64Effect (π.pc code 121) 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (movR64R64Effect (π.pc code 121) 15 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 122) (testR64R64Effect (π.pc code 122) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (testR64R64Effect (π.pc code 122) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 119) (ForAllInputs (DataStorePre (π.pc code 119) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 119) + BitVec.ofNat 64 6)) 1)) (movM8R8Effect (π.pc code 119) 6 2 (.rip (π.rel32 code 12))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 56) (.out (π.pc code 120) (callEffect (fun _ => (π.sym "__malloc_alloc_meta")) (π.pc code 121)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 120) (ForAllInputs (DataPushPre (π.pc code 120))) (callEffect (fun _ => (π.sym "__malloc_alloc_meta")) (π.pc code 121)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.const ⟨64, π.pc code 121⟩) #v[]
    (.terminate (.call ⟨.fn "__malloc_alloc_meta", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ { target := .local 29, kept := #v[], arity := rfl, guard := some (Fin.last 58) })))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 115) (movzxR32M8Effect (π.pc code 115) 7 0 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 115) (ForAllInputs (DataLoadPre (π.pc code 115) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 115) + BitVec.ofNat 64 7)) 1)) (movzxR32M8Effect (π.pc code 115) 7 0 (.rip (π.rel32 code 11))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 116) (leaR32Effect (π.pc code 116) 3 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (leaR32Effect (π.pc code 116) 3 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 117) (cmpAlImm8Effect (π.pc code 117) 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (cmpAlImm8Effect (π.pc code 117) 0xff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 33, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 28, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (movzxR32M8Effect (π.pc code 111) 7 0 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 111) (ForAllInputs (DataLoadPre (π.pc code 111) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 111) + BitVec.ofNat 64 7)) 1)) (movzxR32M8Effect (π.pc code 111) 7 0 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 112) (leaR64Effect (π.pc code 112) 14 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (leaR64Effect (π.pc code 112) 14 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 113) (testR8R8Effect (π.pc code 113) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (testR8R8Effect (π.pc code 113) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 31, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 27, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (movR64R64Effect (π.pc code 108) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (movR64R64Effect (π.pc code 108) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 109) (cmpR64Imm8Effect (π.pc code 109) 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (cmpR64Imm8Effect (π.pc code 109) 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (leaR64Effect (π.pc code 100) 12 (.base 7 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (leaR64Effect (π.pc code 100) 12 (.base 7 (.d8 0x14))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 101) (xorR32R32Effect (π.pc code 101) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (xorR32R32Effect (π.pc code 101) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 102) (movR32Imm32Effect (π.pc code 102) 6 8 0xffffffff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (movR32Imm32Effect (π.pc code 102) 6 8 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 103) (xorR32R32Effect (π.pc code 103) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (xorR32R32Effect (π.pc code 103) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 104) (movR32Imm32Effect (π.pc code 104) 5 1 0x22) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (movR32Imm32Effect (π.pc code 104) 5 1 0x22) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 105) (movR32Imm32Effect (π.pc code 105) 5 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (movR32Imm32Effect (π.pc code 105) 5 2 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 106) (movR64R64Effect (π.pc code 106) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 68) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (movR64R64Effect (π.pc code 106) 6 12) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 69) (.out (π.pc code 107) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 108)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 107) (ForAllInputs (DataPushPre (π.pc code 107))) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 108)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 108⟩) #v[]
    (.terminate (.call ⟨.fn "__mmap", RegMap.args [(0, 0), (1, 63), (2, 65), (3, 3), (4, 69), (5, 5), (6, 67), (7, 61), (8, 59), (9, 57), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 25, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 98) (xorR32R32Effect (π.pc code 98) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (xorR32R32Effect (π.pc code 98) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 70, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 97) (ForAllInputs (DataStorePre (π.pc code 97) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 97) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 97) 6 (.base 0 .none) 0xc) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 97)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 96) (ForAllInputs (DataPushPre (π.pc code 96))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 97)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 97⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 92) (movR64M64Effect (π.pc code 92) 15 (.sib 13 (some 2) 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 13, .gpr 2] []) (.reg (.gpr 15))) #v[13, 2]
    (.letOp (n := 56) (.exec (π.pc code 92) (ForAllInputs (DataLoadPre (π.pc code 92) (fun s => AddrMode.addr (.sib 13 (some 2) 3 (.d8 0x50)) s ((π.pc code 92) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 92) 15 (.sib 13 (some 2) 3 (.d8 0x50))) (Reg.operands [.gpr 13, .gpr 2] [])) #v[13, 2]
    (.letOp (n := 57) (.out (π.pc code 93) (movR32M32LowEffect (π.pc code 93) 3 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 93) (ForAllInputs (DataLoadPre (π.pc code 93) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 93) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 93) 3 (.rip (π.rel32 code 6))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 94) (movsxdR64R32Effect (π.pc code 94) 3 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movsxdR64R32Effect (π.pc code 94) 3 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 48, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (movsxdR64M32Effect (π.pc code 88) 5 2 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 88) (ForAllInputs (DataLoadPre (π.pc code 88) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 88) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 88) 5 2 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 89) (testR32R32Effect (π.pc code 89) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (testR32R32Effect (π.pc code 89) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.out (π.pc code 90) (movR32R32Effect (π.pc code 90) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movR32R32Effect (π.pc code 90) 3 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.pure (condOp 8)) #v[57]
    (.terminate (.condBr (Fin.last 61) ⟨.local 53, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (movR32R32Effect (π.pc code 84) 2 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR32R32Effect (π.pc code 84) 2 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 85) (movR64R64Effect (π.pc code 85) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (movR64R64Effect (π.pc code 85) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.exec (π.pc code 86) (ForAllInputs (DataStorePre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 86) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 86) 2 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 60) (.out (π.pc code 87) (callEffect (fun _ => (π.sym "alloc_slot")) (π.pc code 88)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 87) (ForAllInputs (DataPushPre (π.pc code 87))) (callEffect (fun _ => (π.sym "alloc_slot")) (π.pc code 88)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 88⟩) #v[]
    (.terminate (.call ⟨.fn "alloc_slot", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (cmpR64Imm8Effect (π.pc code 82) 1 0xc) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 82) (cmpR64Imm8Effect (π.pc code 82) 1 0xc) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (cmpR64Imm8Effect (π.pc code 82) 1 0xc) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 52, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (movR32M32Effect (π.pc code 79) 0 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 79) (ForAllInputs (DataLoadPre (π.pc code 79) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 79) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 79) 0 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 80) (testR32R32Effect (π.pc code 80) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (testR32R32Effect (π.pc code 80) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 42, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 17, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (movR32R32Effect (π.pc code 72) 2 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movR32R32Effect (π.pc code 72) 2 6 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 73) (orR32Imm8Effect (π.pc code 73) 3 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (orR32Imm8Effect (π.pc code 73) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 74) (movsxdR64R32Effect (π.pc code 74) 3 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movsxdR64R32Effect (π.pc code 74) 3 0 6) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 75) (movR64M64Effect (π.pc code 75) 15 (.sib 13 (some 0) 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 13, .gpr 0] []) (.reg (.gpr 15))) #v[13, 59]
    (.letOp (n := 62) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 13 (some 0) 3 (.d8 0x50)) s ((π.pc code 75) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 75) 15 (.sib 13 (some 0) 3 (.d8 0x50))) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 59]
    (.letOp (n := 63) (.out (π.pc code 76) (movR64M64Effect (π.pc code 76) 1 (.sib 13 (some 0) 3 (.d32 0x1d0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 13, .gpr 0] []) (.reg (.gpr 1))) #v[13, 59]
    (.letOp (n := 64) (.exec (π.pc code 76) (ForAllInputs (DataLoadPre (π.pc code 76) (fun s => AddrMode.addr (.sib 13 (some 0) 3 (.d32 0x1d0)) s ((π.pc code 76) + BitVec.ofNat 64 8)) 8)) (movR64M64Effect (π.pc code 76) 1 (.sib 13 (some 0) 3 (.d32 0x1d0))) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 59]
    (.letOp (n := 65) (.out (π.pc code 77) (testR64R64Effect (π.pc code 77) 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[61, 61]
    (.letOp (n := 66) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (testR64R64Effect (π.pc code 77) 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[61, 61]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 44, RegMap.args [(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 16, RegMap.args [(0, 59), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 61), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (cmpMImm8Effect (π.pc code 70) 9 64 (.sib 13 (some 3) 3 (.d32 0x1d0)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 3] []) (.flag .ZF)) #v[13, 3]
    (.letOp (n := 56) (.exec (π.pc code 70) (ForAllInputs (DataLoadPre (π.pc code 70) (fun s => AddrMode.addr (.sib 13 (some 3) 3 (.d32 0x1d0)) s ((π.pc code 70) + BitVec.ofNat 64 9)) 8)) (cmpMImm8Effect (π.pc code 70) 9 64 (.sib 13 (some 3) 3 (.d32 0x1d0)) 0x0) (Reg.operands [.gpr 13, .gpr 3] [])) #v[13, 3]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (testR8Imm8LowEffect (π.pc code 68) 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (testR8Imm8LowEffect (π.pc code 68) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (cmpR32Imm8Effect (π.pc code 66) 3 2 0x6) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (cmpR32Imm8Effect (π.pc code 66) 3 2 0x6) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (cmpR32Imm8Effect (π.pc code 64) 3 2 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.out (π.pc code 64) (cmpR32Imm8Effect (π.pc code 64) 3 2 0x1f) (EffectPart.reads (.flag .SF) [.gpr 2] []) (.flag .SF)) #v[2]
    (.letOp (n := 57) (.out (π.pc code 64) (cmpR32Imm8Effect (π.pc code 64) 3 2 0x1f) (EffectPart.reads (.flag .OF) [.gpr 2] []) (.flag .OF)) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (cmpR32Imm8Effect (π.pc code 64) 3 2 0x1f) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (cmpR32Imm8Effect (π.pc code 62) 3 2 0x3) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.out (π.pc code 62) (cmpR32Imm8Effect (π.pc code 62) 3 2 0x3) (EffectPart.reads (.flag .SF) [.gpr 2] []) (.flag .SF)) #v[2]
    (.letOp (n := 57) (.out (π.pc code 62) (cmpR32Imm8Effect (π.pc code 62) 3 2 0x3) (EffectPart.reads (.flag .OF) [.gpr 2] []) (.flag .OF)) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (cmpR32Imm8Effect (π.pc code 62) 3 2 0x3) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 58) (leaR64Effect (π.pc code 58) 13 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (leaR64Effect (π.pc code 58) 13 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 59) (movR64M64Effect (π.pc code 59) 15 (.sib 13 (some 3) 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 13, .gpr 3] []) (.reg (.gpr 15))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.sib 13 (some 3) 3 (.d8 0x50)) s ((π.pc code 59) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 59) 15 (.sib 13 (some 3) 3 (.d8 0x50))) (Reg.operands [.gpr 13, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 60) (testR64R64Effect (π.pc code 60) 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 60) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (testR64R64Effect (π.pc code 60) 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[57, 57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 57), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 57), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 54) (movzxR32M8Effect (π.pc code 54) 7 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 54) (ForAllInputs (DataLoadPre (π.pc code 54) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 54) + BitVec.ofNat 64 7)) 1)) (movzxR32M8Effect (π.pc code 54) 7 0 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 55) (leaR64Effect (π.pc code 55) 14 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (leaR64Effect (π.pc code 55) 14 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 56) (testR8R8Effect (π.pc code 56) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (testR8R8Effect (π.pc code 56) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 40, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 9, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movsxdR64R32Effect (π.pc code 53) 3 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movsxdR64R32Effect (π.pc code 53) 3 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 8, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (addR32Imm8Effect (π.pc code 52) 3 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (addR32Imm8Effect (π.pc code 52) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 7, RegMap.args [(1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (leaR32Effect (π.pc code 41) 7 2 (.abs (some 0) 2 0xfffffffc)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (leaR32Effect (π.pc code 41) 7 2 (.abs (some 0) 2 0xfffffffc)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 42) (leaR32Effect (π.pc code 42) 3 0 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (leaR32Effect (π.pc code 42) 3 0 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 43) (cdqeEffect (π.pc code 43) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (cdqeEffect (π.pc code 43) 2) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 44) (movzxR32M16Effect (π.pc code 44) 4 7 (.sib 6 (some 0) 1 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6, .gpr 0] []) (.reg (.gpr 7))) #v[6, 59]
    (.letOp (n := 62) (.exec (π.pc code 44) (ForAllInputs (DataLoadPre (π.pc code 44) (fun s => AddrMode.addr (.sib 6 (some 0) 1 .none) s ((π.pc code 44) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 44) 4 7 (.sib 6 (some 0) 1 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 59]
    (.letOp (n := 63) (.out (π.pc code 45) (leaR32Effect (π.pc code 45) 3 0 (.base 2 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (leaR32Effect (π.pc code 45) 3 0 (.base 2 (.d8 0x2))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 46) (cmpR64R64Effect (π.pc code 46) 7 1) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 1] []) (.flag .CF)) #v[61, 1]
    (.letOp (n := 66) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (cmpR64R64Effect (π.pc code 46) 7 1) (Reg.operands [.gpr 7, .gpr 1] [])) #v[61, 1]
    (.letOp (n := 67) (.out (π.pc code 47) (atFlags (condHolds 2) (cmovR32R32Effect (π.pc code 47) 3 2 0)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 2))) #v[55, 63, 65]
    (.letOp (n := 68) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (atFlags (condHolds 2) (cmovR32R32Effect (π.pc code 47) 3 2 0)) (Reg.operands [.gpr 2, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[55, 63, 65]
    (.letOp (n := 69) (.out (π.pc code 48) (movsxdR64R32Effect (π.pc code 48) 3 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movsxdR64R32Effect (π.pc code 48) 3 3 2) (Reg.operands [.gpr 2] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 49) (movzxR32M16Effect (π.pc code 49) 4 0 (.sib 6 (some 3) 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 3] []) (.reg (.gpr 0))) #v[6, 69]
    (.letOp (n := 72) (.exec (π.pc code 49) (ForAllInputs (DataLoadPre (π.pc code 49) (fun s => AddrMode.addr (.sib 6 (some 3) 1 .none) s ((π.pc code 49) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 49) 4 0 (.sib 6 (some 3) 1 .none)) (Reg.operands [.gpr 6, .gpr 3] [])) #v[6, 69]
    (.letOp (n := 73) (.out (π.pc code 50) (cmpR64R64Effect (π.pc code 50) 0 1) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 1] []) (.flag .CF)) #v[71, 1]
    (.letOp (n := 74) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (cmpR64R64Effect (π.pc code 50) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[71, 1]
    (.letOp (n := 75) (.pure (condOp 3)) #v[73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 8, RegMap.args [(0, 71), (1, 1), (2, 67), (3, 69), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 6, RegMap.args [(0, 71), (1, 1), (2, 67), (3, 69), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (orR32R32Effect (π.pc code 30) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 2]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (orR32R32Effect (π.pc code 30) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 57) (.out (π.pc code 31) (movR32R32Effect (π.pc code 31) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR32R32Effect (π.pc code 31) 2 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 32) (shrR32Effect (π.pc code 32) 3 2 8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (shrR32Effect (π.pc code 32) 3 2 8) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 33) (orR32R32Effect (π.pc code 33) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[55, 59]
    (.letOp (n := 62) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (orR32R32Effect (π.pc code 33) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 59]
    (.letOp (n := 63) (.out (π.pc code 34) (leaR32Effect (π.pc code 34) 3 2 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (leaR32Effect (π.pc code 34) 3 2 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 35) (notR32Effect (π.pc code 35) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (notR32Effect (π.pc code 35) 2 0) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 36) (andR32R32Effect (π.pc code 36) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (andR32R32Effect (π.pc code 36) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[65, 63]
    (.letOp (n := 69) (.out (π.pc code 37) (leaR64Effect (π.pc code 37) 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (leaR64Effect (π.pc code 37) 2 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 38) (imulR32R32Imm32Effect (π.pc code 38) 6 0 0 0x76be629) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (imulR32R32Imm32Effect (π.pc code 38) 6 0 0 0x76be629) (Reg.operands [.gpr 0] [])) #v[67]
    (.letOp (n := 73) (.out (π.pc code 39) (shrR32Effect (π.pc code 39) 3 0 27) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (shrR32Effect (π.pc code 39) 3 0 27) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 40) (movsxR32M8Effect (π.pc code 40) 4 0 (.sib 2 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[69, 73]
    (.letOp (n := 76) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 40) + BitVec.ofNat 64 4)) 1)) (movsxR32M8Effect (π.pc code 40) 4 0 (.sib 2 (some 0) 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[69, 73]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 75), (1, 1), (2, 69), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (leaR64Effect (π.pc code 18) 1 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (leaR64Effect (π.pc code 18) 1 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 19) (leaR64Effect (π.pc code 19) 6 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (leaR64Effect (π.pc code 19) 6 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 20) (movR32R32Effect (π.pc code 20) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32R32Effect (π.pc code 20) 2 2 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 21) (movR32R32Effect (π.pc code 21) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32R32Effect (π.pc code 21) 2 0 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 22) (shrR32Effect (π.pc code 22) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (shrR32Effect (π.pc code 22) 2 2 1) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 23) (shrR32Effect (π.pc code 23) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (shrR32Effect (π.pc code 23) 3 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 24) (orR32R32Effect (π.pc code 24) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (orR32R32Effect (π.pc code 24) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[65, 63]
    (.letOp (n := 69) (.out (π.pc code 25) (movR32R32Effect (π.pc code 25) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR32R32Effect (π.pc code 25) 2 2 0) (Reg.operands [.gpr 0] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 26) (shrR32Effect (π.pc code 26) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (shrR32Effect (π.pc code 26) 3 2 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 27) (orR32R32Effect (π.pc code 27) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[67, 71]
    (.letOp (n := 74) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (orR32R32Effect (π.pc code 27) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[67, 71]
    (.letOp (n := 75) (.out (π.pc code 28) (movR32R32Effect (π.pc code 28) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR32R32Effect (π.pc code 28) 2 2 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.letOp (n := 77) (.out (π.pc code 29) (shrR32Effect (π.pc code 29) 3 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[75]
    (.letOp (n := 78) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (shrR32Effect (π.pc code 29) 3 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[75]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 73), (1, 55), (2, 77), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (leaR64Effect (π.pc code 13) 0 (.base 7 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR64Effect (π.pc code 13) 0 (.base 7 (.d8 0x3))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 15) (shrR64Effect (π.pc code 15) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (shrR64Effect (π.pc code 15) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 16) (cmpRaxImm32Effect (π.pc code 16) 0x9f) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 62) (.out (π.pc code 16) (cmpRaxImm32Effect (π.pc code 16) 0x9f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (cmpRaxImm32Effect (π.pc code 16) 0x9f) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 7, RegMap.args [(0, 55), (1, 1), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64R64Effect (π.pc code 10) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64R64Effect (π.pc code 10) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 11) (cmpR64Imm32Effect (π.pc code 11) 7 0x1ffeb) (EffectPart.reads (.flag .CF) [.gpr 7] []) (.flag .CF)) #v[7]
    (.letOp (n := 58) (.out (π.pc code 11) (cmpR64Imm32Effect (π.pc code 11) 7 0x1ffeb) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR64Imm32Effect (π.pc code 11) 7 0x1ffeb) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64Imm64Effect (π.pc code 0) 0 0x7fffffffffffeffe) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64Imm64Effect (π.pc code 0) 0 0x7fffffffffffeffe) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[57, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[57, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 69) (.out (π.pc code 7) (subR64Imm8Effect (π.pc code 7) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm8Effect (π.pc code 7) 4 0x18) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 8) (cmpR64R64Effect (π.pc code 8) 0 7) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 7] []) (.flag .CF)) #v[55, 7]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (cmpR64R64Effect (π.pc code 8) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 73) (.pure (condOp 2)) #v[71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 21, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) .nil .nil) .nil) (.node (b47 π) .nil .nil)) (.node (b23 π) (.node (b39 π) (.node
    (b71 π) .nil .nil) .nil) (.node (b55 π) .nil .nil))) (.node (b11 π) (.node (b19 π) (.node
    (b35 π) (.node (b67 π) .nil .nil) .nil) (.node (b51 π) .nil .nil)) (.node (b27 π) (.node
    (b43 π) .nil .nil) (.node (b59 π) .nil .nil)))) (.node (b5 π) (.node (b9 π) (.node (b17 π)
    (.node (b33 π) (.node (b65 π) .nil .nil) .nil) (.node (b49 π) .nil .nil)) (.node (b25 π)
    (.node (b41 π) .nil .nil) (.node (b57 π) .nil .nil))) (.node (b13 π) (.node (b21 π) (.node
    (b37 π) (.node (b69 π) .nil .nil) .nil) (.node (b53 π) .nil .nil)) (.node (b29 π) (.node
    (b45 π) .nil .nil) (.node (b61 π) .nil .nil))))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) (.node (b32 π) (.node (b64 π) .nil .nil) .nil) (.node (b48 π) .nil .nil))
    (.node (b24 π) (.node (b40 π) .nil .nil) (.node (b56 π) .nil .nil))) (.node (b12 π) (.node
    (b20 π) (.node (b36 π) (.node (b68 π) .nil .nil) .nil) (.node (b52 π) .nil .nil)) (.node
    (b28 π) (.node (b44 π) .nil .nil) (.node (b60 π) .nil .nil)))) (.node (b6 π) (.node (b10 π)
    (.node (b18 π) (.node (b34 π) (.node (b66 π) .nil .nil) .nil) (.node (b50 π) .nil .nil))
    (.node (b26 π) (.node (b42 π) .nil .nil) (.node (b58 π) .nil .nil))) (.node (b14 π) (.node
    (b22 π) (.node (b38 π) (.node (b70 π) .nil .nil) .nil) (.node (b54 π) .nil .nil)) (.node
    (b30 π) (.node (b46 π) .nil .nil) (.node (b62 π) .nil .nil))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__libc_malloc_impl", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x407670 : Nat := 0
noncomputable abbrev block_0x407691 : Nat := 1
noncomputable abbrev block_0x4076a1 : Nat := 2
noncomputable abbrev block_0x4076b4 : Nat := 3
noncomputable abbrev block_0x4076d6 : Nat := 4
noncomputable abbrev block_0x4076fa : Nat := 5
noncomputable abbrev block_0x40771f : Nat := 6
noncomputable abbrev block_0x407722 : Nat := 7
noncomputable abbrev block_0x407725 : Nat := 8
noncomputable abbrev block_0x40773b : Nat := 9
noncomputable abbrev block_0x407750 : Nat := 10
noncomputable abbrev block_0x407759 : Nat := 11
noncomputable abbrev block_0x40775e : Nat := 12
noncomputable abbrev block_0x407763 : Nat := 13
noncomputable abbrev block_0x407768 : Nat := 14
noncomputable abbrev block_0x407773 : Nat := 15
noncomputable abbrev block_0x407791 : Nat := 16
noncomputable abbrev block_0x40779d : Nat := 17
noncomputable abbrev block_0x4077a7 : Nat := 18
noncomputable abbrev block_0x4077b5 : Nat := 19
noncomputable abbrev block_0x4077c5 : Nat := 20
noncomputable abbrev block_0x4077d8 : Nat := 21
noncomputable abbrev block_0x4077dd : Nat := 22
noncomputable abbrev block_0x4077e3 : Nat := 23
noncomputable abbrev block_0x4077ea : Nat := 24
noncomputable abbrev block_0x40780b : Nat := 25
noncomputable abbrev block_0x407814 : Nat := 26
noncomputable abbrev block_0x407826 : Nat := 27
noncomputable abbrev block_0x407834 : Nat := 28
noncomputable abbrev block_0x40783f : Nat := 29
noncomputable abbrev block_0x40784b : Nat := 30
noncomputable abbrev block_0x407893 : Nat := 31
noncomputable abbrev block_0x40789b : Nat := 32
noncomputable abbrev block_0x40789d : Nat := 33
noncomputable abbrev block_0x4078b0 : Nat := 34
noncomputable abbrev block_0x4078bb : Nat := 35
noncomputable abbrev block_0x4078c0 : Nat := 36
noncomputable abbrev block_0x4078ca : Nat := 37
noncomputable abbrev block_0x4078d2 : Nat := 38
noncomputable abbrev block_0x4078dd : Nat := 39
noncomputable abbrev block_0x4078e2 : Nat := 40
noncomputable abbrev block_0x4078ee : Nat := 41
noncomputable abbrev block_0x4078f7 : Nat := 42
noncomputable abbrev block_0x407903 : Nat := 43
noncomputable abbrev block_0x40790c : Nat := 44
noncomputable abbrev block_0x40791c : Nat := 45
noncomputable abbrev block_0x407925 : Nat := 46
noncomputable abbrev block_0x407935 : Nat := 47
noncomputable abbrev block_0x40795f : Nat := 48
noncomputable abbrev block_0x407967 : Nat := 49
noncomputable abbrev block_0x40796e : Nat := 50
noncomputable abbrev block_0x407978 : Nat := 51
noncomputable abbrev block_0x407989 : Nat := 52
noncomputable abbrev block_0x40798d : Nat := 53
noncomputable abbrev block_0x407995 : Nat := 54
noncomputable abbrev block_0x40799a : Nat := 55
noncomputable abbrev block_0x4079b7 : Nat := 56
noncomputable abbrev block_0x4079e3 : Nat := 57
noncomputable abbrev block_0x4079ed : Nat := 58
noncomputable abbrev block_0x4079f3 : Nat := 59
noncomputable abbrev block_0x4079f4 : Nat := 60
noncomputable abbrev block_0x4079fc : Nat := 61
noncomputable abbrev block_0x407a21 : Nat := 62
noncomputable abbrev block_0x407a2e : Nat := 63
noncomputable abbrev block_0x407a31 : Nat := 64
noncomputable abbrev block_0x407a35 : Nat := 65
noncomputable abbrev block_0x407a4a : Nat := 66
noncomputable abbrev block_0x407a6d : Nat := 67
noncomputable abbrev block_0x407a7d : Nat := 68
noncomputable abbrev block_0x407a87 : Nat := 69
noncomputable abbrev block_0x407a92 : Nat := 70
noncomputable abbrev block_0x407aa1 : Nat := 71

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 72 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 72 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__libc_malloc_impl
