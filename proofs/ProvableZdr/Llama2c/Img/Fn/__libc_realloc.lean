/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Adc
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bt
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

namespace ProvableZdr.Llama2c.Img.Fn.__libc_realloc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def bytes0 : List UInt8 :=
  [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x49, 0x89, 0xF4, 0x55, 0x53, 0x48, 0x83, 0xEC,
    0x18, 0x48, 0x85, 0xFF, 0x0F, 0x84, 0xDC, 0x00, 0x00, 0x00, 0x48, 0xB8, 0xFE, 0xEF, 0xFF, 0xFF,
    0xFF, 0xFF, 0xFF, 0x7F, 0x48, 0x39, 0xF0, 0x0F, 0x82, 0x69, 0x01, 0x00, 0x00, 0x48, 0x89, 0xFB,
    0x40, 0xF6, 0xC7, 0x0F, 0x74, 0x01, 0xF4, 0x0F, 0xB6, 0x43, 0xFD, 0x0F, 0xB7, 0x53, 0xFE, 0x89,
    0xC6, 0x89, 0xC7, 0x83, 0xE6, 0x1F, 0x83, 0xE7, 0x1F, 0x80, 0x7B, 0xFC, 0x00, 0x74, 0x12, 0x85,
    0xD2, 0x74, 0x01, 0xF4, 0x48, 0x63, 0x53, 0xF8, 0x81, 0xFA, 0xFF, 0xFF, 0x00, 0x00, 0x7F, 0x01,
    0xF4, 0x89, 0xD1, 0x48, 0x89, 0xD8, 0xC1, 0xE1, 0x04, 0x48, 0x63, 0xC9, 0x48, 0x29, 0xC8, 0x48,
    0x8B, 0x68, 0xF0, 0x48, 0x8D, 0x48, 0xF0, 0x48, 0x3B, 0x4D, 0x10, 0x74, 0x01, 0xF4, 0x0F, 0xB6,
    0x4D, 0x20, 0x83, 0xE1, 0x1F, 0x39, 0xCF, 0x7E, 0x01, 0xF4, 0x8B, 0x45, 0x18, 0x0F, 0xA3, 0xF0,
    0x73, 0x01, 0xF4, 0x8B, 0x45, 0x1C, 0x0F, 0xA3, 0xF0, 0x73, 0x01, 0xF4, 0x48, 0x89, 0xE8, 0x48,
    0x8B, 0x35, 0x00, 0x00, 0x00, 0x00, 0x48, 0x25, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0x39, 0x30, 0x74,
    0x01, 0xF4, 0x0F, 0xB7, 0x4D, 0x20, 0x89, 0xC8, 0x66, 0xC1, 0xE8, 0x06, 0x83, 0xE0, 0x3F, 0x3C,
    0x2F, 0x77, 0x49, 0x83, 0xE0, 0x3F, 0x48, 0x8D, 0x35, 0x00, 0x00, 0x00, 0x00, 0x0F, 0xB7, 0x0C,
    0x46, 0x89, 0xF8, 0x0F, 0xAF, 0xC1, 0x39, 0xC2, 0x7D, 0x10, 0xF4, 0x0F, 0xB7, 0x45, 0x20, 0x66,
    0xC1, 0xE8, 0x06, 0x83, 0xE0, 0x3F, 0x0F, 0xB7, 0x0C, 0x46, 0x8D, 0x47, 0x01, 0x0F, 0xAF, 0xC1,
    0x39, 0xC2, 0x7C, 0x22, 0xEB, 0x1F, 0x48, 0x83, 0xC4, 0x18, 0x48, 0x89, 0xF7, 0x5B, 0x5D, 0x41,
    0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xE9, 0x00, 0x00, 0x00, 0x00, 0xF7, 0xD1, 0x66, 0xF7,
    0xC1, 0xC0, 0x0F, 0x74, 0x01, 0xF4, 0x48, 0x81, 0x7D, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x0F, 0x86,
    0xDD, 0x01, 0x00, 0x00, 0x48, 0x8B, 0x45, 0x20, 0x48, 0x25, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0x89,
    0xC1, 0x48, 0xC1, 0xE9, 0x04, 0x48, 0x83, 0xE9, 0x01, 0x48, 0x39, 0xD1, 0x0F, 0x83, 0x09, 0x03,
    0x00, 0x00, 0xF4, 0x0F, 0xB6, 0x4B, 0xFD, 0x89, 0xCA, 0x83, 0xE2, 0x1F, 0xF6, 0x45, 0x20, 0x1F,
    0x0F, 0x85, 0xB4, 0x01, 0x00, 0x00, 0x48, 0x81, 0x7D, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x0F, 0x86,
    0xA6, 0x01, 0x00, 0x00, 0x48, 0x8B, 0x45, 0x20, 0x48, 0x25, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0x83,
    0xE8, 0x10, 0xE9, 0xAE, 0x01, 0x00, 0x00, 0x3C, 0x05, 0x74, 0x01, 0xF4, 0x8B, 0x42, 0xFC, 0x48,
    0x83, 0xF8, 0x04, 0x77, 0x01, 0xF4, 0x80, 0x7A, 0xFB, 0x00, 0x0F, 0x84, 0xBB, 0x01, 0x00, 0x00,
    0xF4, 0xE9, 0xB5, 0x01, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x31, 0xED, 0xC7, 0x00, 0x0C,
    0x00, 0x00, 0x00, 0xE9, 0xD5, 0x00, 0x00, 0x00, 0x49, 0x8D, 0x7C, 0x24, 0x03, 0x48, 0x89, 0xF8,
    0x48, 0xC1, 0xE8, 0x04, 0x48, 0x81, 0xFF, 0x9F, 0x00, 0x00, 0x00, 0x0F, 0x86, 0xCE, 0x00, 0x00,
    0x00, 0x48, 0x8D, 0x78, 0x01, 0x4C, 0x8D, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0xF8, 0x89,
    0xF8, 0x41, 0xD1, 0xE8, 0xC1, 0xE8, 0x02, 0x44, 0x09, 0xC0, 0x41, 0x89, 0xC0, 0x41, 0xC1, 0xE8,
    0x02, 0x44, 0x09, 0xC0, 0x41, 0x89, 0xC0, 0x41, 0xC1, 0xE8, 0x04, 0x44, 0x09, 0xC0, 0x41, 0x89,
    0xC0, 0x41, 0xC1, 0xE8, 0x08, 0x44, 0x09, 0xC0, 0x44, 0x8D, 0x40, 0x01, 0xF7, 0xD0, 0x44, 0x21,
    0xC0, 0x4C, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x69, 0xC0, 0x29, 0xE6, 0x6B, 0x07, 0xC1, 0xE8,
    0x1B, 0x41, 0x0F, 0xBE, 0x04, 0x00, 0x44, 0x8D, 0x04, 0x85, 0xFC, 0xFF, 0xFF, 0xFF, 0x41, 0x8D,
    0x40, 0x01, 0x4C, 0x63, 0xD0, 0x47, 0x0F, 0xB7, 0x14, 0x51, 0x49, 0x39, 0xFA, 0x73, 0x08, 0x41,
    0x8D, 0x40, 0x03, 0x41, 0x83, 0xC0, 0x02, 0x4D, 0x63, 0xC0, 0x47, 0x0F, 0xB7, 0x04, 0x41, 0x49,
    0x39, 0xF8, 0x83, 0xD0, 0x00, 0x40, 0x0F, 0xB6, 0xF6, 0x39, 0xC6, 0x7E, 0x47, 0x4C, 0x89, 0xE7,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC5, 0x48, 0x85, 0xC0, 0x74, 0x20, 0x49, 0x29, 0xDD,
    0x4C, 0x89, 0xE2, 0x48, 0x89, 0xC7, 0x48, 0x89, 0xDE, 0x4D, 0x39, 0xE5, 0x49, 0x0F, 0x46, 0xD5,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4,
    0x18, 0x48, 0x89, 0xE8, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0x83,
    0xC0, 0x01, 0xEB, 0xB1, 0x31, 0xF6, 0x44, 0x29, 0xE1, 0x74, 0x14, 0x89, 0xC8, 0xF7, 0xD8, 0x48,
    0x98, 0xC6, 0x04, 0x02, 0x00, 0x83, 0xF9, 0x04, 0x7F, 0x16, 0x89, 0xCE, 0xC1, 0xE6, 0x05, 0x0F,
    0xB6, 0x43, 0xFD, 0x48, 0x89, 0xDD, 0x83, 0xE0, 0x1F, 0x01, 0xF0, 0x88, 0x43, 0xFD, 0xEB, 0xBD,
    0x89, 0x4A, 0xFC, 0xBE, 0xA0, 0xFF, 0xFF, 0xFF, 0xC6, 0x42, 0xFB, 0x00, 0xEB, 0xE1, 0xB9, 0x01,
    0x00, 0x00, 0x00, 0x4C, 0x89, 0xFA, 0x31, 0xC0, 0x4C, 0x89, 0x44, 0x24, 0x08, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x4C, 0x8B, 0x44, 0x24, 0x08, 0x48, 0x89, 0xC7, 0xE9, 0xEF, 0x00, 0x00, 0x00, 0x44,
    0x89, 0x7F, 0xFC, 0xBA, 0xA0, 0xFF, 0xFF, 0xFF, 0xC6, 0x47, 0xFB, 0x00, 0xE9, 0x39, 0x01, 0x00,
    0x00, 0x0F, 0xB6, 0x4B, 0xFD, 0x89, 0xCA, 0x83, 0xE2, 0x1F, 0x0F, 0xB7, 0x45, 0x20, 0x48, 0x8D,
    0x35, 0x00, 0x00, 0x00, 0x00, 0x66, 0xC1, 0xE8, 0x06, 0x83, 0xE0, 0x3F, 0x0F, 0xB7, 0x04, 0x46,
    0xC1, 0xE0, 0x04, 0x48, 0x98, 0x0F, 0xB6, 0xD2, 0x48, 0x8B, 0x75, 0x10, 0x48, 0x0F, 0xAF, 0xD0,
    0x4C, 0x8D, 0x44, 0x16, 0x10, 0x49, 0x8D, 0x54, 0x00, 0xFC, 0x89, 0xC8, 0xC0, 0xE8, 0x05, 0x80,
    0xF9, 0x9F, 0x0F, 0x87, 0x2F, 0xFE, 0xFF, 0xFF, 0x0F, 0xB6, 0xC0, 0x48, 0x89, 0xD1, 0x48, 0x29,
    0xD9, 0x48, 0x39, 0xC1, 0x73, 0x01, 0xF4, 0x49, 0x89, 0xD5, 0x49, 0x29, 0xC5, 0x41, 0x80, 0x7D,
    0x00, 0x00, 0x74, 0x01, 0xF4, 0x80, 0x3A, 0x00, 0x74, 0x01, 0xF4, 0x0F, 0xB7, 0x7D, 0x20, 0xB8,
    0xEB, 0xFF, 0x01, 0x00, 0x89, 0xFE, 0x66, 0xC1, 0xEE, 0x06, 0x83, 0xE6, 0x3F, 0x48, 0x39, 0xC1,
    0x48, 0x0F, 0x46, 0xC1, 0x4C, 0x39, 0xE0, 0x0F, 0x83, 0x1B, 0xFE, 0xFF, 0xFF, 0x49, 0x81, 0xFC,
    0xEB, 0xFF, 0x01, 0x00, 0x0F, 0x86, 0xB3, 0xFE, 0xFF, 0xFF, 0x40, 0x80, 0xFE, 0x2F, 0x0F, 0x86,
    0xA9, 0xFE, 0xFF, 0xFF, 0xF7, 0xD7, 0x66, 0xF7, 0xC7, 0xC0, 0x0F, 0x74, 0x01, 0xF4, 0x49, 0x89,
    0xDE, 0x48, 0x8B, 0x75, 0x20, 0x48, 0x8B, 0x7D, 0x10, 0x4D, 0x29, 0xC6, 0x4F, 0x8D, 0x84, 0x26,
    0x13, 0x10, 0x00, 0x00, 0x48, 0x81, 0xE6, 0x00, 0xF0, 0xFF, 0xFF, 0x4D, 0x89, 0xC7, 0x49, 0x81,
    0xE7, 0x00, 0xF0, 0xFF, 0xFF, 0x4C, 0x39, 0xFE, 0x0F, 0x85, 0xF0, 0xFE, 0xFF, 0xFF, 0x48, 0x83,
    0xFF, 0xFF, 0x0F, 0x84, 0x65, 0xFE, 0xFF, 0xFF, 0x48, 0x8B, 0x45, 0x20, 0x48, 0x89, 0x7D, 0x10,
    0x49, 0x83, 0xEF, 0x14, 0x48, 0x83, 0xC7, 0x10, 0x49, 0x81, 0xE0, 0x00, 0xF0, 0xFF, 0xFF, 0x31]

noncomputable def bytes1 : List UInt8 :=
  [0xD2, 0x25, 0xFF, 0x0F, 0x00, 0x00, 0x4C, 0x09, 0xC0, 0x48, 0x89, 0x45, 0x20, 0x4A, 0x8D, 0x2C,
    0x37, 0x4C, 0x01, 0xFF, 0x4D, 0x29, 0xF7, 0xC6, 0x07, 0x00, 0x45, 0x29, 0xE7, 0x74, 0x1B, 0x44,
    0x89, 0xF8, 0xF7, 0xD8, 0x48, 0x98, 0xC6, 0x04, 0x07, 0x00, 0x41, 0x83, 0xFF, 0x04, 0x0F, 0x8F,
    0xBB, 0xFE, 0xFF, 0xFF, 0x44, 0x89, 0xFA, 0xC1, 0xE2, 0x05, 0x0F, 0xB6, 0x45, 0xFD, 0x83, 0xE0,
    0x1F, 0x01, 0xD0, 0x88, 0x45, 0xFD, 0xE9, 0x32, 0xFE, 0xFF, 0xFF, 0x0F, 0xB6, 0x4B, 0xFD, 0x89,
    0xCA, 0x83, 0xE2, 0x1F, 0xF6, 0x45, 0x20, 0x1F, 0x0F, 0x84, 0x10, 0xFD, 0xFF, 0xFF, 0xE9, 0xA7,
    0xFE, 0xFF, 0xFF]

noncomputable def code : FuncCode where
  bytes := [bytes0, bytes1].flatten
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 2), (0x8, 3), (0xb, 1), (0xc, 1), (0xd, 4),
    (0x11, 3), (0x14, 6), (0x1a, 10), (0x24, 3), (0x27, 6), (0x2d, 3), (0x30, 4), (0x34, 2),
    (0x36, 1), (0x37, 4), (0x3b, 4), (0x3f, 2), (0x41, 2), (0x43, 3), (0x46, 3), (0x49, 4),
    (0x4d, 2), (0x4f, 2), (0x51, 2), (0x53, 1), (0x54, 4), (0x58, 6), (0x5e, 2), (0x60, 1),
    (0x61, 2), (0x63, 3), (0x66, 3), (0x69, 3), (0x6c, 3), (0x6f, 4), (0x73, 4), (0x77, 4),
    (0x7b, 2), (0x7d, 1), (0x7e, 4), (0x82, 3), (0x85, 2), (0x87, 2), (0x89, 1), (0x8a, 3),
    (0x8d, 3), (0x90, 2), (0x92, 1), (0x93, 3), (0x96, 3), (0x99, 2), (0x9b, 1), (0x9c, 3),
    (0x9f, 7), (0xa6, 6), (0xac, 3), (0xaf, 2), (0xb1, 1), (0xb2, 4), (0xb6, 2), (0xb8, 4),
    (0xbc, 3), (0xbf, 2), (0xc1, 2), (0xc3, 3), (0xc6, 7), (0xcd, 4), (0xd1, 2), (0xd3, 3),
    (0xd6, 2), (0xd8, 2), (0xda, 1), (0xea, 3), (0xed, 3), (0xf0, 2), (0xf2, 2), (0xf4, 2),
    (0xf6, 4), (0xfa, 3), (0xfd, 1), (0xfe, 1), (0xff, 2), (0x101, 2), (0x103, 2), (0x105, 2),
    (0x107, 5), (0x10c, 2), (0x10e, 5), (0x113, 2), (0x115, 1), (0x116, 8), (0x11e, 6), (0x124, 4),
    (0x128, 6), (0x12e, 3), (0x131, 4), (0x135, 4), (0x139, 3), (0x13c, 6), (0x142, 1), (0x16e, 4),
    (0x172, 5), (0x177, 2), (0x179, 2), (0x17b, 1), (0x17c, 3), (0x17f, 4), (0x183, 2), (0x185, 1),
    (0x186, 4), (0x18a, 6), (0x190, 1), (0x196, 5), (0x19b, 2), (0x19d, 6), (0x1a3, 5), (0x1a8, 5),
    (0x1ad, 3), (0x1b0, 4), (0x1b4, 7), (0x1bb, 6), (0x1c1, 4), (0x1c5, 7), (0x1cc, 3), (0x1cf, 2),
    (0x1d1, 3), (0x1d4, 3), (0x1d7, 3), (0x1da, 3), (0x1dd, 4), (0x1e1, 3), (0x1e4, 3), (0x1e7, 4),
    (0x1eb, 3), (0x1ee, 3), (0x1f1, 4), (0x1f5, 3), (0x1f8, 4), (0x1fc, 2), (0x1fe, 3), (0x201, 7),
    (0x208, 6), (0x20e, 3), (0x211, 5), (0x216, 8), (0x21e, 4), (0x222, 3), (0x225, 5), (0x22a, 3),
    (0x22d, 2), (0x22f, 4), (0x233, 4), (0x237, 3), (0x23a, 5), (0x23f, 3), (0x242, 3), (0x245, 4),
    (0x249, 2), (0x24b, 2), (0x24d, 3), (0x250, 5), (0x255, 3), (0x258, 3), (0x25b, 2), (0x25d, 3),
    (0x260, 3), (0x263, 3), (0x266, 3), (0x269, 3), (0x26c, 4), (0x270, 5), (0x275, 3), (0x278, 5),
    (0x27d, 4), (0x281, 3), (0x284, 1), (0x285, 1), (0x286, 2), (0x288, 2), (0x28a, 2), (0x28c, 2),
    (0x28e, 1), (0x28f, 3), (0x292, 2), (0x294, 2), (0x296, 3), (0x299, 2), (0x29b, 2), (0x29d, 2),
    (0x29f, 2), (0x2a1, 4), (0x2a5, 3), (0x2a8, 2), (0x2aa, 2), (0x2ac, 3), (0x2af, 4), (0x2b3, 3),
    (0x2b6, 3), (0x2b9, 2), (0x2bb, 3), (0x2be, 2), (0x2c0, 3), (0x2c3, 5), (0x2c8, 4), (0x2cc, 2),
    (0x2ce, 5), (0x2d3, 3), (0x2d6, 2), (0x2d8, 5), (0x2dd, 5), (0x2e2, 5), (0x2e7, 3), (0x2ea, 5),
    (0x2ef, 4), (0x2f3, 5), (0x2f8, 4), (0x2fc, 5), (0x301, 4), (0x305, 2), (0x307, 3), (0x30a, 4),
    (0x30e, 7), (0x315, 4), (0x319, 3), (0x31c, 4), (0x320, 3), (0x323, 2), (0x325, 3), (0x328, 4),
    (0x32c, 4), (0x330, 5), (0x335, 5), (0x33a, 2), (0x33c, 3), (0x33f, 3), (0x342, 6), (0x348, 3),
    (0x34b, 3), (0x34e, 3), (0x351, 3), (0x354, 2), (0x356, 1), (0x357, 3), (0x35a, 3), (0x35d, 5),
    (0x362, 2), (0x364, 1), (0x365, 3), (0x368, 2), (0x36a, 1), (0x36b, 4), (0x36f, 5), (0x374, 2),
    (0x376, 4), (0x37a, 3), (0x37d, 3), (0x380, 4), (0x384, 3), (0x387, 6), (0x38d, 7), (0x394, 6),
    (0x39a, 4), (0x39e, 6), (0x3a4, 2), (0x3a6, 5), (0x3ab, 2), (0x3ad, 1), (0x3ae, 3), (0x3b1, 4),
    (0x3b5, 4), (0x3b9, 3), (0x3bc, 8), (0x3c4, 7), (0x3cb, 3), (0x3ce, 7), (0x3d5, 3), (0x3d8, 6),
    (0x3de, 4), (0x3e2, 6), (0x3e8, 4), (0x3ec, 4), (0x3f0, 4), (0x3f4, 4), (0x3f8, 7), (0x3ff, 2),
    (0x401, 5), (0x406, 3), (0x409, 4), (0x40d, 4), (0x411, 3), (0x414, 3), (0x417, 3), (0x41a, 3),
    (0x41d, 2), (0x41f, 3), (0x422, 2), (0x424, 2), (0x426, 4), (0x42a, 4), (0x42e, 6), (0x434, 3),
    (0x437, 3), (0x43a, 4), (0x43e, 3), (0x441, 2), (0x443, 3), (0x446, 5), (0x44b, 4), (0x44f, 2),
    (0x451, 3), (0x454, 4), (0x458, 6), (0x45e, 5)]
  relocs := [⟨0xa2, .pc32, "__malloc_context", (-4)⟩, ⟨0xc9, .pc32, "__malloc_size_classes", (-4)⟩,
    ⟨0x108, .plt32, "__libc_malloc_impl", (-4)⟩, ⟨0x197, .plt32, "__errno_location", (-4)⟩,
    ⟨0x1c8, .pc32, "__malloc_size_classes", (-4)⟩, ⟨0x204, .pc32, "debruijn32.0@4155c0", (-4)⟩,
    ⟨0x251, .plt32, "__libc_malloc_impl", (-4)⟩, ⟨0x271, .plt32, "memcpy", (-4)⟩,
    ⟨0x279, .plt32, "__libc_free", (-4)⟩, ⟨0x2de, .plt32, "__mremap", (-4)⟩,
    ⟨0x311, .pc32, "__malloc_size_classes", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xd (.node 0x34 (.node 0x60 (.node 0xb8
    (.node 0x1cf (.node 0x374 .nil .nil) .nil) (.node 0x29d .nil .nil)) (.node 0x124 (.node 0x245
    (.node 0x3ff .nil .nil) .nil) (.node 0x30a .nil .nil))) (.node 0x8a (.node 0xf4 (.node 0x201
    (.node 0x3b1 .nil .nil) .nil) (.node 0x2cc .nil .nil)) (.node 0x185 (.node 0x278
    (.node 0x434 .nil .nil) .nil) (.node 0x348 .nil .nil)))) (.node 0x49 (.node 0x77 (.node 0xd3
    (.node 0x1e7 (.node 0x394 .nil .nil) .nil) (.node 0x2b3 .nil .nil)) (.node 0x16e (.node 0x25d
    (.node 0x41a .nil .nil) .nil) (.node 0x328 .nil .nil))) (.node 0x9c (.node 0x105 (.node 0x22a
    (.node 0x3d8 .nil .nil) .nil) (.node 0x2ea .nil .nil)) (.node 0x1a8 (.node 0x28c
    (.node 0x44f .nil .nil) .nil) (.node 0x35d .nil .nil))))) (.node 0x24 (.node 0x3f (.node 0x69
    (.node 0xc3 (.node 0x1da (.node 0x380 .nil .nil) .nil) (.node 0x2a8 .nil .nil)) (.node 0x135
    (.node 0x250 (.node 0x40d .nil .nil) .nil) (.node 0x31c .nil .nil))) (.node 0x93 (.node 0xfe
    (.node 0x216 (.node 0x3c4 .nil .nil) .nil) (.node 0x2d8 .nil .nil)) (.node 0x196 (.node 0x285
    (.node 0x441 .nil .nil) .nil) (.node 0x354 .nil .nil)))) (.node 0x53 (.node 0x82 (.node 0xea
    (.node 0x1f5 (.node 0x3a6 .nil .nil) .nil) (.node 0x2be .nil .nil)) (.node 0x17b (.node 0x269
    (.node 0x424 .nil .nil) .nil) (.node 0x33a .nil .nil))) (.node 0xaf (.node 0x113 (.node 0x237
    (.node 0x3ec .nil .nil) .nil) (.node 0x2fc .nil .nil)) (.node 0x1bb (.node 0x294
    (.node 0x45e .nil .nil) .nil) (.node 0x368 .nil .nil)))))) (.node 0xb (.node 0x14 (.node 0x37
    (.node 0x63 (.node 0xbf (.node 0x1d4 (.node 0x37a .nil .nil) .nil) (.node 0x2a1 .nil .nil))
    (.node 0x12e (.node 0x24b (.node 0x406 .nil .nil) .nil) (.node 0x315 .nil .nil))) (.node 0x90
    (.node 0xfa (.node 0x20e (.node 0x3b9 .nil .nil) .nil) (.node 0x2d3 .nil .nil)) (.node 0x18a
    (.node 0x281 (.node 0x43a .nil .nil) .nil) (.node 0x34e .nil .nil)))) (.node 0x4f (.node 0x7d
    (.node 0xd8 (.node 0x1ee (.node 0x39e .nil .nil) .nil) (.node 0x2b9 .nil .nil)) (.node 0x177
    (.node 0x263 (.node 0x41f .nil .nil) .nil) (.node 0x330 .nil .nil))) (.node 0xa6 (.node 0x10c
    (.node 0x22f (.node 0x3e2 .nil .nil) .nil) (.node 0x2f3 .nil .nil)) (.node 0x1b0 (.node 0x28f
    (.node 0x454 .nil .nil) .nil) (.node 0x364 .nil .nil))))) (.node 0x2d (.node 0x43 (.node 0x6f
    (.node 0xcd (.node 0x1e1 (.node 0x387 .nil .nil) .nil) (.node 0x2ac .nil .nil)) (.node 0x13c
    (.node 0x258 (.node 0x414 .nil .nil) .nil) (.node 0x323 .nil .nil))) (.node 0x99 (.node 0x101
    (.node 0x222 (.node 0x3ce .nil .nil) .nil) (.node 0x2e2 .nil .nil)) (.node 0x19d (.node 0x288
    (.node 0x446 .nil .nil) .nil) (.node 0x357 .nil .nil)))) (.node 0x58 (.node 0x87 (.node 0xf0
    (.node 0x1fc (.node 0x3ad .nil .nil) .nil) (.node 0x2c3 .nil .nil)) (.node 0x17f (.node 0x270
    (.node 0x42a .nil .nil) .nil) (.node 0x33f .nil .nil))) (.node 0xb2 (.node 0x116 (.node 0x23f
    (.node 0x3f4 .nil .nil) .nil) (.node 0x305 .nil .nil)) (.node 0x1c5 (.node 0x299 .nil .nil)
    (.node 0x36b .nil .nil))))))) (.node 0x4 (.node 0x8 (.node 0x11 (.node 0x36 (.node 0x61
    (.node 0xbc (.node 0x1d1 (.node 0x376 .nil .nil) .nil) (.node 0x29f .nil .nil)) (.node 0x128
    (.node 0x249 (.node 0x401 .nil .nil) .nil) (.node 0x30e .nil .nil))) (.node 0x8d (.node 0xf6
    (.node 0x208 (.node 0x3b5 .nil .nil) .nil) (.node 0x2ce .nil .nil)) (.node 0x186 (.node 0x27d
    (.node 0x437 .nil .nil) .nil) (.node 0x34b .nil .nil)))) (.node 0x4d (.node 0x7b (.node 0xd6
    (.node 0x1eb (.node 0x39a .nil .nil) .nil) (.node 0x2b6 .nil .nil)) (.node 0x172 (.node 0x260
    (.node 0x41d .nil .nil) .nil) (.node 0x32c .nil .nil))) (.node 0x9f (.node 0x107 (.node 0x22d
    (.node 0x3de .nil .nil) .nil) (.node 0x2ef .nil .nil)) (.node 0x1ad (.node 0x28e
    (.node 0x451 .nil .nil) .nil) (.node 0x362 .nil .nil))))) (.node 0x27 (.node 0x41 (.node 0x6c
    (.node 0xc6 (.node 0x1dd (.node 0x384 .nil .nil) .nil) (.node 0x2aa .nil .nil)) (.node 0x139
    (.node 0x255 (.node 0x411 .nil .nil) .nil) (.node 0x320 .nil .nil))) (.node 0x96 (.node 0xff
    (.node 0x21e (.node 0x3cb .nil .nil) .nil) (.node 0x2dd .nil .nil)) (.node 0x19b (.node 0x286
    (.node 0x443 .nil .nil) .nil) (.node 0x356 .nil .nil)))) (.node 0x54 (.node 0x85 (.node 0xed
    (.node 0x1f8 (.node 0x3ab .nil .nil) .nil) (.node 0x2c0 .nil .nil)) (.node 0x17c (.node 0x26c
    (.node 0x426 .nil .nil) .nil) (.node 0x33c .nil .nil))) (.node 0xb1 (.node 0x115 (.node 0x23a
    (.node 0x3f0 .nil .nil) .nil) (.node 0x301 .nil .nil)) (.node 0x1c1 (.node 0x296 .nil .nil)
    (.node 0x36a .nil .nil)))))) (.node 0xc (.node 0x1a (.node 0x3b (.node 0x66 (.node 0xc1
    (.node 0x1d7 (.node 0x37d .nil .nil) .nil) (.node 0x2a5 .nil .nil)) (.node 0x131 (.node 0x24d
    (.node 0x409 .nil .nil) .nil) (.node 0x319 .nil .nil))) (.node 0x92 (.node 0xfd (.node 0x211
    (.node 0x3bc .nil .nil) .nil) (.node 0x2d6 .nil .nil)) (.node 0x190 (.node 0x284
    (.node 0x43e .nil .nil) .nil) (.node 0x351 .nil .nil)))) (.node 0x51 (.node 0x7e (.node 0xda
    (.node 0x1f1 (.node 0x3a4 .nil .nil) .nil) (.node 0x2bb .nil .nil)) (.node 0x179 (.node 0x266
    (.node 0x422 .nil .nil) .nil) (.node 0x335 .nil .nil))) (.node 0xac (.node 0x10e (.node 0x233
    (.node 0x3e8 .nil .nil) .nil) (.node 0x2f8 .nil .nil)) (.node 0x1b4 (.node 0x292
    (.node 0x458 .nil .nil) .nil) (.node 0x365 .nil .nil))))) (.node 0x30 (.node 0x46 (.node 0x73
    (.node 0xd1 (.node 0x1e4 (.node 0x38d .nil .nil) .nil) (.node 0x2af .nil .nil)) (.node 0x142
    (.node 0x25b (.node 0x417 .nil .nil) .nil) (.node 0x325 .nil .nil))) (.node 0x9b (.node 0x103
    (.node 0x225 (.node 0x3d5 .nil .nil) .nil) (.node 0x2e7 .nil .nil)) (.node 0x1a3 (.node 0x28a
    (.node 0x44b .nil .nil) .nil) (.node 0x35a .nil .nil)))) (.node 0x5e (.node 0x89 (.node 0xf2
    (.node 0x1fe (.node 0x3ae .nil .nil) .nil) (.node 0x2c8 .nil .nil)) (.node 0x183 (.node 0x275
    (.node 0x42e .nil .nil) .nil) (.node 0x342 .nil .nil))) (.node 0xb6 (.node 0x11e (.node 0x242
    (.node 0x3f8 .nil .nil) .nil) (.node 0x307 .nil .nil)) (.node 0x1cc (.node 0x29b .nil .nil)
    (.node 0x36f .nil .nil))))))))
  firsts := (.node 0x0 (.node 0xa (.node 0x10 (.node 0x1c (.node 0x33 (.node 0x69
    (.node 0xf0 .nil .nil) .nil) (.node 0xa7 (.node 0x131 .nil .nil) .nil)) (.node 0x4f
    (.node 0x77 (.node 0x108 .nil .nil) .nil) (.node 0xcc .nil .nil))) (.node 0x2a (.node 0x3d
    (.node 0x70 (.node 0xfa .nil .nil) .nil) (.node 0xbb .nil .nil)) (.node 0x5d (.node 0x9b
    (.node 0x118 .nil .nil) .nil) (.node 0xdc .nil .nil)))) (.node 0x19 (.node 0x20 (.node 0x37
    (.node 0x6c (.node 0xf5 .nil .nil) .nil) (.node 0xb0 (.node 0x13b .nil .nil) .nil))
    (.node 0x59 (.node 0x8b (.node 0x10d .nil .nil) .nil) (.node 0xd5 .nil .nil))) (.node 0x2f
    (.node 0x4a (.node 0x73 (.node 0xfd .nil .nil) .nil) (.node 0xc4 .nil .nil)) (.node 0x66
    (.node 0xa2 (.node 0x129 .nil .nil) .nil) (.node 0xe6 .nil .nil))))) (.node 0xd (.node 0x11
    (.node 0x1f (.node 0x36 (.node 0x6b (.node 0xf4 .nil .nil) .nil) (.node 0xae
    (.node 0x136 .nil .nil) .nil)) (.node 0x50 (.node 0x7c (.node 0x10a .nil .nil) .nil)
    (.node 0xd0 .nil .nil))) (.node 0x2e (.node 0x43 (.node 0x72 (.node 0xfc .nil .nil) .nil)
    (.node 0xbe .nil .nil)) (.node 0x5f (.node 0x9f (.node 0x11a .nil .nil) .nil)
    (.node 0xdf .nil .nil)))) (.node 0x1b (.node 0x29 (.node 0x3c (.node 0x6f
    (.node 0xf9 .nil .nil) .nil) (.node 0xb9 .nil .nil)) (.node 0x5c (.node 0x99
    (.node 0x10e .nil .nil) .nil) (.node 0xd8 .nil .nil))) (.node 0x32 (.node 0x4b (.node 0x74
    (.node 0x106 .nil .nil) .nil) (.node 0xc6 .nil .nil)) (.node 0x67 (.node 0xa4
    (.node 0x12f .nil .nil) .nil) (.node 0xef .nil .nil))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 1] (.node [0] (.node [2, 4, 1]
    (.node [2, 2, 1] (.node [2, 1] (.node [2, 2, 2, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 3, 2, 3] (.node [2, 2, 2, 1, 0] .nil .nil) .nil)) (.node [0]
    (.node [2, 2, 2, 3, 1] (.node [3, 1] .nil .nil) .nil) (.node [1, 2, 1, 0] .nil .nil)))
    (.node [2, 2, 4, 1] (.node [2, 2, 2, 2, 3, 1] (.node [2, 1] (.node [2, 1] .nil .nil) .nil)
    (.node [2, 3, 1] .nil .nil)) (.node [3, 1] (.node [2, 2, 2, 2] (.node [2, 1] .nil .nil) .nil)
    (.node [2, 2, 2] .nil .nil)))) (.node [2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 1]
    (.node [2, 2, 2, 2, 1] (.node [2, 3, 1] (.node [2, 2, 2, 1] .nil .nil) .nil)
    (.node [2, 2, 3, 3, 3, 3, 3, 3, 3] (.node [0] .nil .nil) .nil)) (.node [2, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [0] .nil .nil) .nil)
    (.node [2, 2, 0] .nil .nil))) (.node [2, 2, 1] (.node [0] (.node [3]
    (.node [2, 2, 2, 2, 2, 3, 2, 2, 1] .nil .nil) .nil) (.node [2, 2] .nil .nil)) (.node [0]
    (.node [2, 3] (.node [2, 2, 2, 1, 4, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2, 2, 2, 3, 1] .nil .nil))))) (.node [2, 2, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 1] (.node [0] (.node [0] (.node [0] (.node [0] .nil .nil) .nil)
    (.node [2, 3] (.node [2, 2, 2, 2, 1] .nil .nil) .nil)) (.node [2, 2, 3, 3, 3, 3, 3, 3, 0]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 1, 3] .nil .nil))) (.node [0] (.node [2, 2, 2, 2, 2, 3, 1] (.node [0]
    (.node [0] .nil .nil) .nil) (.node [2, 2, 2, 1, 4, 1] .nil .nil)) (.node [2, 2, 2, 2, 2, 2, 1]
    (.node [2, 4, 1] (.node [2, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 1, 3, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2, 2, 2] .nil .nil)))) (.node [0] (.node [0] (.node [0] (.node [0]
    (.node [0] .nil .nil) .nil) (.node [2, 0] .nil .nil)) (.node [0] (.node [2, 2]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 1] .nil .nil) .nil) (.node [1, 2, 1, 0] .nil .nil)))
    (.node [0] (.node [2, 2, 3, 1] (.node [2, 1, 0] (.node [3, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 1, 0] .nil .nil)) (.node [2, 0] (.node [2, 2, 1]
    (.node [2, 2] .nil .nil) .nil) (.node [2] .nil .nil))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffe (.node 0x0 (.node 0x6dff81ffc0ded8
    (.node 0x6dff81ffc0defc (.node 0x6dff81ffc0df3d (.node 0x6dff81ffc0df3d .nil .nil) .nil)
    (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc00ff6 .nil .nil) .nil)) (.node 0x0
    (.node 0x6dff81ffc0ff7e (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc00f9e .nil .nil))) (.node 0x6dff81ffc0defc (.node 0x6dff81ffc0debc
    (.node 0x6dff81ffc0df3d (.node 0x6dff81ffc0ff3e .nil .nil) .nil)
    (.node 0x6dff81ffc01f9e .nil .nil)) (.node 0x6dff81ffc0de3c (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0de38 .nil .nil))))
    (.node 0x6dff81ffc0dedc (.node 0x6dff81ffc0dedc (.node 0x6dff81ffc0debc
    (.node 0x6dff81ffc0df3c (.node 0x6dff81ffc0df3f .nil .nil) .nil) (.node 0x6dff81ffc00ff6
    (.node 0x6dff81ffc0de3e .nil .nil) .nil)) (.node 0x6dff81ffc0de3e (.node 0x6dff81ffc0fbff
    (.node 0x0 .nil .nil) .nil) (.node 0x6dff81ffc0fe7f .nil .nil))) (.node 0x6dff81ffc0defc
    (.node 0x0 (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff3e .nil .nil) .nil)
    (.node 0x6dff81ffc00f9e .nil .nil)) (.node 0x0 (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc08ff2 .nil .nil) .nil) (.node 0x6dff81ffc0de3f .nil .nil)))))
    (.node 0x6dff81ffc0de90 (.node 0x6dff81ffc0de18 (.node 0x0 (.node 0x0 (.node 0x0
    (.node 0x0 .nil .nil) .nil) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0de39 .nil .nil) .nil))
    (.node 0x6dff81ffc00f57 (.node 0x6dff81ffc0f87f (.node 0x6dff81ffc03fbf .nil .nil) .nil)
    (.node 0x6dff81ffc0fff8 .nil .nil))) (.node 0x0 (.node 0x6dff81ffc0debd (.node 0x0
    (.node 0x0 .nil .nil) .nil) (.node 0x6dff81ffc00f9e .nil .nil)) (.node 0x6dff81ffc0de3c
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0dff2 .nil .nil) .nil)
    (.node 0x6dff81ffc0de3e .nil .nil)))) (.node 0x0 (.node 0x0 (.node 0x0 (.node 0x0
    (.node 0x0 .nil .nil) .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x0
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc03f3f .nil .nil) .nil)
    (.node 0x6dff81ffc08ff2 .nil .nil))) (.node 0x0 (.node 0x6dff81ffc0debe
    (.node 0x6dff81ffc00fd7 (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc00fde .nil .nil)) (.node 0x6dff81ffc0de3f (.node 0x6dff81ffc0ffdf
    (.node 0x6dff81ffc08ff2 .nil .nil) .nil) (.node 0x6dff81ffc0df3d .nil .nil))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b81 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 60, RegMap.args (entryMap (live 81)) 55⟩)

@[cfg_block] noncomputable def b80 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 310) (movzxR32M8Effect (π.pc code 310) 4 1 (.base 3 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 310) (ForAllInputs (DataLoadPre (π.pc code 310) (fun s => AddrMode.addr (.base 3 (.d8 0xfd)) s ((π.pc code 310) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 310) 4 1 (.base 3 (.d8 0xfd))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 311) (movR32R32Effect (π.pc code 311) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 311) (fun s => s.RIP = (π.pc code 311)) (movR32R32Effect (π.pc code 311) 2 2 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 312) (andR32Imm8Effect (π.pc code 312) 3 2 0x1f) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 312) (fun s => s.RIP = (π.pc code 312)) (andR32Imm8Effect (π.pc code 312) 3 2 0x1f) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 313) (testM8Imm8Effect (π.pc code 313) 4 (.base 5 (.d8 0x20)) 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 313) (ForAllInputs (DataLoadPre (π.pc code 313) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 313) + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect (π.pc code 313) 4 (.base 5 (.d8 0x20)) 0x1f) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 30, RegMap.args [(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 81, RegMap.args [(0, 0), (1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b79 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 305) (movzxR32M8Effect (π.pc code 305) 4 0 (.base 5 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 305) (ForAllInputs (DataLoadPre (π.pc code 305) (fun s => AddrMode.addr (.base 5 (.d8 0xfd)) s ((π.pc code 305) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 305) 4 0 (.base 5 (.d8 0xfd))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 306) (andR32Imm8Effect (π.pc code 306) 3 0 0x1f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 306) (fun s => s.RIP = (π.pc code 306)) (andR32Imm8Effect (π.pc code 306) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 307) (addR32R32Effect (π.pc code 307) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 2]
    (.letOp (n := 60) (.exec (π.pc code 307) (fun s => s.RIP = (π.pc code 307)) (addR32R32Effect (π.pc code 307) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 2]
    (.letOp (n := 61) (.exec (π.pc code 308) (ForAllInputs (DataStorePre (π.pc code 308) (fun s => AddrMode.addr (.base 5 (.d8 0xfd)) s ((π.pc code 308) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 308) 3 0 (.base 5 (.d8 0xfd))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[59, 5]
    (.terminate (.br ⟨.local 49, RegMap.args [(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b78 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 303) (movR32R32Effect (π.pc code 303) 3 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 303) (fun s => s.RIP = (π.pc code 303)) (movR32R32Effect (π.pc code 303) 3 2 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 304) (shlR32Effect (π.pc code 304) 3 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 304) (fun s => s.RIP = (π.pc code 304)) (shlR32Effect (π.pc code 304) 3 2 5) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 79, RegMap.args [(1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b77 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 297) (movR32R32Effect (π.pc code 297) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 297) (fun s => s.RIP = (π.pc code 297)) (movR32R32Effect (π.pc code 297) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 298) (negR32Effect (π.pc code 298) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 298) (fun s => s.RIP = (π.pc code 298)) (negR32Effect (π.pc code 298) 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 299) (cdqeEffect (π.pc code 299) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 299) (fun s => s.RIP = (π.pc code 299)) (cdqeEffect (π.pc code 299) 2) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 300) (ForAllInputs (DataStorePre (π.pc code 300) (fun s => AddrMode.addr (.sib 7 (some 0) 0 .none) s ((π.pc code 300) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 300) (.sib 7 (some 0) 0 .none) 0x0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 59]
    (.letOp (n := 62) (.out (π.pc code 301) (cmpR32Imm8Effect (π.pc code 301) 4 15 0x4) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 63) (.out (π.pc code 301) (cmpR32Imm8Effect (π.pc code 301) 4 15 0x4) (EffectPart.reads (.flag .SF) [.gpr 15] []) (.flag .SF)) #v[15]
    (.letOp (n := 64) (.out (π.pc code 301) (cmpR32Imm8Effect (π.pc code 301) 4 15 0x4) (EffectPart.reads (.flag .OF) [.gpr 15] []) (.flag .OF)) #v[15]
    (.letOp (n := 65) (.exec (π.pc code 301) (fun s => s.RIP = (π.pc code 301)) (cmpR32Imm8Effect (π.pc code 301) 4 15 0x4) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 66) (.pure (condOp 15)) #v[62, 63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 58, RegMap.args [(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 78, RegMap.args [(0, 59), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b76 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 282) (movR64M64Effect (π.pc code 282) 0 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 282) (ForAllInputs (DataLoadPre (π.pc code 282) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 282) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 282) 0 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 283) (ForAllInputs (DataStorePre (π.pc code 283) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 283) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 283) 7 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 5] [])) #v[7, 5]
    (.letOp (n := 58) (.out (π.pc code 284) (subR64Imm8Effect (π.pc code 284) 15 0x14) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 284) (fun s => s.RIP = (π.pc code 284)) (subR64Imm8Effect (π.pc code 284) 15 0x14) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 60) (.out (π.pc code 285) (addR64Imm8Effect (π.pc code 285) 7 0x10) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 61) (.exec (π.pc code 285) (fun s => s.RIP = (π.pc code 285)) (addR64Imm8Effect (π.pc code 285) 7 0x10) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 62) (.out (π.pc code 286) (andR64Imm32Effect (π.pc code 286) 8 0xfffff000) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 63) (.exec (π.pc code 286) (fun s => s.RIP = (π.pc code 286)) (andR64Imm32Effect (π.pc code 286) 8 0xfffff000) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 64) (.out (π.pc code 287) (xorR32R32Effect (π.pc code 287) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 287) (fun s => s.RIP = (π.pc code 287)) (xorR32R32Effect (π.pc code 287) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.out (π.pc code 288) (andEaxImm32Effect (π.pc code 288) 0xfff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 67) (.exec (π.pc code 288) (fun s => s.RIP = (π.pc code 288)) (andEaxImm32Effect (π.pc code 288) 0xfff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 68) (.out (π.pc code 289) (orR64R64Effect (π.pc code 289) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[66, 62]
    (.letOp (n := 69) (.exec (π.pc code 289) (fun s => s.RIP = (π.pc code 289)) (orR64R64Effect (π.pc code 289) 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[66, 62]
    (.letOp (n := 70) (.exec (π.pc code 290) (ForAllInputs (DataStorePre (π.pc code 290) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 290) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 290) 0 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[68, 5]
    (.letOp (n := 71) (.out (π.pc code 291) (leaR64Effect (π.pc code 291) 5 (.sib 7 (some 14) 0 .none)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7, .gpr 14] []) (.reg (.gpr 5))) #v[60, 14]
    (.letOp (n := 72) (.exec (π.pc code 291) (fun s => s.RIP = (π.pc code 291)) (leaR64Effect (π.pc code 291) 5 (.sib 7 (some 14) 0 .none)) (Reg.operands [.gpr 7, .gpr 14] [])) #v[60, 14]
    (.letOp (n := 73) (.out (π.pc code 292) (addR64R64Effect (π.pc code 292) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 15] []) (.reg (.gpr 7))) #v[60, 58]
    (.letOp (n := 74) (.exec (π.pc code 292) (fun s => s.RIP = (π.pc code 292)) (addR64R64Effect (π.pc code 292) 7 15) (Reg.operands [.gpr 7, .gpr 15] [])) #v[60, 58]
    (.letOp (n := 75) (.out (π.pc code 293) (subR64R64Effect (π.pc code 293) 15 14) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 14] []) (.reg (.gpr 15))) #v[58, 14]
    (.letOp (n := 76) (.exec (π.pc code 293) (fun s => s.RIP = (π.pc code 293)) (subR64R64Effect (π.pc code 293) 15 14) (Reg.operands [.gpr 15, .gpr 14] [])) #v[58, 14]
    (.letOp (n := 77) (.exec (π.pc code 294) (ForAllInputs (DataStorePre (π.pc code 294) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 294) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 294) (.base 7 .none) 0x0) (Reg.operands [.gpr 7] [])) #v[73]
    (.letOp (n := 78) (.out (π.pc code 295) (subR32R32Effect (π.pc code 295) 3 15 12) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 12] []) (.reg (.gpr 15))) #v[75, 12]
    (.letOp (n := 79) (.out (π.pc code 295) (subR32R32Effect (π.pc code 295) 3 15 12) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 12] []) (.flag .ZF)) #v[75, 12]
    (.letOp (n := 80) (.exec (π.pc code 295) (fun s => s.RIP = (π.pc code 295)) (subR32R32Effect (π.pc code 295) 3 15 12) (Reg.operands [.gpr 15, .gpr 12] [])) #v[75, 12]
    (.letOp (n := 81) (.pure (condOp 4)) #v[79]
    (.terminate (.condBr (Fin.last 81) ⟨.local 79, RegMap.args [(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 78), (19, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩ ⟨.local 77, RegMap.args [(0, 68), (1, 1), (2, 64), (4, 4), (5, 71), (6, 6), (7, 73), (8, 62), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 78), (19, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b75 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 280) (cmpR64Imm8Effect (π.pc code 280) 7 0xff) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 280) (fun s => s.RIP = (π.pc code 280)) (cmpR64Imm8Effect (π.pc code 280) 7 0xff) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 76, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b74 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 270) (movR64R64Effect (π.pc code 270) 14 3) (EffectPart.reads (.reg (.gpr 14)) [.gpr 3] []) (.reg (.gpr 14))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 270) (fun s => s.RIP = (π.pc code 270)) (movR64R64Effect (π.pc code 270) 14 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 271) (movR64M64Effect (π.pc code 271) 6 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 271) (ForAllInputs (DataLoadPre (π.pc code 271) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 271) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 271) 6 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 272) (movR64M64Effect (π.pc code 272) 7 (.base 5 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 272) (ForAllInputs (DataLoadPre (π.pc code 272) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 272) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 272) 7 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 273) (subR64R64Effect (π.pc code 273) 14 8) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 8] []) (.reg (.gpr 14))) #v[55, 8]
    (.letOp (n := 62) (.exec (π.pc code 273) (fun s => s.RIP = (π.pc code 273)) (subR64R64Effect (π.pc code 273) 14 8) (Reg.operands [.gpr 14, .gpr 8] [])) #v[55, 8]
    (.letOp (n := 63) (.out (π.pc code 274) (leaR64Effect (π.pc code 274) 8 (.sib 14 (some 12) 0 (.d32 0x1013))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 14, .gpr 12] []) (.reg (.gpr 8))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 274) (fun s => s.RIP = (π.pc code 274)) (leaR64Effect (π.pc code 274) 8 (.sib 14 (some 12) 0 (.d32 0x1013))) (Reg.operands [.gpr 14, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 65) (.out (π.pc code 275) (andR64Imm32Effect (π.pc code 275) 6 0xfffff000) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 275) (fun s => s.RIP = (π.pc code 275)) (andR64Imm32Effect (π.pc code 275) 6 0xfffff000) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 67) (.out (π.pc code 276) (movR64R64Effect (π.pc code 276) 15 8) (EffectPart.reads (.reg (.gpr 15)) [.gpr 8] []) (.reg (.gpr 15))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 276) (fun s => s.RIP = (π.pc code 276)) (movR64R64Effect (π.pc code 276) 15 8) (Reg.operands [.gpr 8] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 277) (andR64Imm32Effect (π.pc code 277) 15 0xfffff000) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 277) (fun s => s.RIP = (π.pc code 277)) (andR64Imm32Effect (π.pc code 277) 15 0xfffff000) (Reg.operands [.gpr 15] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 278) (cmpR64R64Effect (π.pc code 278) 6 15) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 15] []) (.flag .ZF)) #v[65, 69]
    (.letOp (n := 72) (.exec (π.pc code 278) (fun s => s.RIP = (π.pc code 278)) (cmpR64R64Effect (π.pc code 278) 6 15) (Reg.operands [.gpr 6, .gpr 15] [])) #v[65, 69]
    (.letOp (n := 73) (.pure (condOp 5)) #v[71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 56, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 59), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 69), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

@[cfg_block] noncomputable def b73 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 73)) 55⟩ { target := .local 73, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b72 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 266) (notR32Effect (π.pc code 266) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 266) (fun s => s.RIP = (π.pc code 266)) (notR32Effect (π.pc code 266) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 267) (testR16Imm16Effect (π.pc code 267) 5 7 0xfc0) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 267) (fun s => s.RIP = (π.pc code 267)) (testR16Imm16Effect (π.pc code 267) 5 7 0xfc0) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 74, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 73, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b71 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 264) (cmpR8Imm8Effect (π.pc code 264) 4 6 0x2f) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 264) (cmpR8Imm8Effect (π.pc code 264) 4 6 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 264) (fun s => s.RIP = (π.pc code 264)) (cmpR8Imm8Effect (π.pc code 264) 4 6 0x2f) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 72, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b70 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 262) (cmpR64Imm32Effect (π.pc code 262) 12 0x1ffeb) (EffectPart.reads (.flag .CF) [.gpr 12] []) (.flag .CF)) #v[12]
    (.letOp (n := 56) (.out (π.pc code 262) (cmpR64Imm32Effect (π.pc code 262) 12 0x1ffeb) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 262) (fun s => s.RIP = (π.pc code 262)) (cmpR64Imm32Effect (π.pc code 262) 12 0x1ffeb) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 71, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b69 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 253) (movzxR32M16Effect (π.pc code 253) 4 7 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 253) (ForAllInputs (DataLoadPre (π.pc code 253) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 253) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 253) 4 7 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 254) (movR32Imm32Effect (π.pc code 254) 5 0 0x1ffeb) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 254) (fun s => s.RIP = (π.pc code 254)) (movR32Imm32Effect (π.pc code 254) 5 0 0x1ffeb) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 255) (movR32R32Effect (π.pc code 255) 2 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 255) (fun s => s.RIP = (π.pc code 255)) (movR32R32Effect (π.pc code 255) 2 6 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 256) (shrR16Effect (π.pc code 256) 4 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 256) (fun s => s.RIP = (π.pc code 256)) (shrR16Effect (π.pc code 256) 4 6 6) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 257) (andR32Imm8Effect (π.pc code 257) 3 6 0x3f) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 257) (fun s => s.RIP = (π.pc code 257)) (andR32Imm8Effect (π.pc code 257) 3 6 0x3f) (Reg.operands [.gpr 6] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 258) (cmpR64R64Effect (π.pc code 258) 1 0) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 0] []) (.flag .CF)) #v[1, 57]
    (.letOp (n := 66) (.out (π.pc code 258) (cmpR64R64Effect (π.pc code 258) 1 0) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 0] []) (.flag .ZF)) #v[1, 57]
    (.letOp (n := 67) (.exec (π.pc code 258) (fun s => s.RIP = (π.pc code 258)) (cmpR64R64Effect (π.pc code 258) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 57]
    (.letOp (n := 68) (.out (π.pc code 259) (atFlags (condHolds 6) (cmovR64R64Effect (π.pc code 259) 4 0 1)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 0))) #v[57, 1, 65, 66]
    (.letOp (n := 69) (.exec (π.pc code 259) (fun s => s.RIP = (π.pc code 259)) (atFlags (condHolds 6) (cmovR64R64Effect (π.pc code 259) 4 0 1)) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[57, 1, 65, 66]
    (.letOp (n := 70) (.out (π.pc code 260) (cmpR64R64Effect (π.pc code 260) 0 12) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 12] []) (.flag .CF)) #v[68, 12]
    (.letOp (n := 71) (.exec (π.pc code 260) (fun s => s.RIP = (π.pc code 260)) (cmpR64R64Effect (π.pc code 260) 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[68, 12]
    (.letOp (n := 72) (.pure (condOp 3)) #v[70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 39, RegMap.args [(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 70, RegMap.args [(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 63), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b68 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 68)) 55⟩ { target := .local 68, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 250) (cmpM8Imm8Effect (π.pc code 250) 3 (.base 2 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 250) (ForAllInputs (DataLoadPre (π.pc code 250) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 250) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 250) 3 (.base 2 .none) 0x0) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 69, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 68, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b66 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 66)) 55⟩ { target := .local 66, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 245) (movR64R64Effect (π.pc code 245) 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 245) (fun s => s.RIP = (π.pc code 245)) (movR64R64Effect (π.pc code 245) 13 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 246) (subR64R64Effect (π.pc code 246) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 0] []) (.reg (.gpr 13))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 246) (fun s => s.RIP = (π.pc code 246)) (subR64R64Effect (π.pc code 246) 13 0) (Reg.operands [.gpr 13, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 247) (cmpM8Imm8Effect (π.pc code 247) 5 (.base 13 (.d8 0x0)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 247) (ForAllInputs (DataLoadPre (π.pc code 247) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 247) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 247) 5 (.base 13 (.d8 0x0)) 0x0) (Reg.operands [.gpr 13] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 67, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 66, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b64 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 64)) 55⟩ { target := .local 64, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 240) (movR64R64Effect (π.pc code 240) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (movR64R64Effect (π.pc code 240) 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 241) (subR64R64Effect (π.pc code 241) 1 3) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 3] []) (.reg (.gpr 1))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 241) (fun s => s.RIP = (π.pc code 241)) (subR64R64Effect (π.pc code 241) 1 3) (Reg.operands [.gpr 1, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 242) (cmpR64R64Effect (π.pc code 242) 1 0) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 0] []) (.flag .CF)) #v[57, 0]
    (.letOp (n := 60) (.exec (π.pc code 242) (fun s => s.RIP = (π.pc code 242)) (cmpR64R64Effect (π.pc code 242) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[57, 0]
    (.letOp (n := 61) (.pure (condOp 3)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 65, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 64, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 239) (movzxR32R8Effect (π.pc code 239) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 239) (fun s => s.RIP = (π.pc code 239)) (movzxR32R8Effect (π.pc code 239) 3 0 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 63, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 230) (movzxR32R8Effect (π.pc code 230) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 230) (fun s => s.RIP = (π.pc code 230)) (movzxR32R8Effect (π.pc code 230) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 231) (movR64M64Effect (π.pc code 231) 6 (.base 5 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 231) (ForAllInputs (DataLoadPre (π.pc code 231) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 231) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 231) 6 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 232) (imulR64R64Effect (π.pc code 232) 4 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 232) (fun s => s.RIP = (π.pc code 232)) (imulR64R64Effect (π.pc code 232) 4 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.out (π.pc code 233) (leaR64Effect (π.pc code 233) 8 (.sib 6 (some 2) 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 6, .gpr 2] []) (.reg (.gpr 8))) #v[57, 59]
    (.letOp (n := 62) (.exec (π.pc code 233) (fun s => s.RIP = (π.pc code 233)) (leaR64Effect (π.pc code 233) 8 (.sib 6 (some 2) 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 2] [])) #v[57, 59]
    (.letOp (n := 63) (.out (π.pc code 234) (leaR64Effect (π.pc code 234) 2 (.sib 8 (some 0) 0 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 8, .gpr 0] []) (.reg (.gpr 2))) #v[61, 0]
    (.letOp (n := 64) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (leaR64Effect (π.pc code 234) 2 (.sib 8 (some 0) 0 (.d8 0xfc))) (Reg.operands [.gpr 8, .gpr 0] [])) #v[61, 0]
    (.letOp (n := 65) (.out (π.pc code 235) (movR32R32Effect (π.pc code 235) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 66) (.exec (π.pc code 235) (fun s => s.RIP = (π.pc code 235)) (movR32R32Effect (π.pc code 235) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 67) (.out (π.pc code 236) (shrR8Effect (π.pc code 236) 3 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 236) (fun s => s.RIP = (π.pc code 236)) (shrR8Effect (π.pc code 236) 3 0 5) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 237) (cmpR8Imm8Effect (π.pc code 237) 3 1 0x9f) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[1]
    (.letOp (n := 70) (.out (π.pc code 237) (cmpR8Imm8Effect (π.pc code 237) 3 1 0x9f) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 71) (.exec (π.pc code 237) (fun s => s.RIP = (π.pc code 237)) (cmpR8Imm8Effect (π.pc code 237) 3 1 0x9f) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 72) (.pure (condOp 7)) #v[69, 70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 31, RegMap.args [(0, 67), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 57), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 62, RegMap.args [(0, 67), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 57), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 223) (movzxR32M16Effect (π.pc code 223) 4 0 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 223) (ForAllInputs (DataLoadPre (π.pc code 223) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 223) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 223) 4 0 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 224) (leaR64Effect (π.pc code 224) 6 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 224) (fun s => s.RIP = (π.pc code 224)) (leaR64Effect (π.pc code 224) 6 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 225) (shrR16Effect (π.pc code 225) 4 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 225) (fun s => s.RIP = (π.pc code 225)) (shrR16Effect (π.pc code 225) 4 0 6) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 226) (andR32Imm8Effect (π.pc code 226) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 226) (fun s => s.RIP = (π.pc code 226)) (andR32Imm8Effect (π.pc code 226) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 227) (movzxR32M16Effect (π.pc code 227) 4 0 (.sib 6 (some 0) 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 0] []) (.reg (.gpr 0))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 227) (ForAllInputs (DataLoadPre (π.pc code 227) (fun s => AddrMode.addr (.sib 6 (some 0) 1 .none) s ((π.pc code 227) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 227) 4 0 (.sib 6 (some 0) 1 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 228) (shlR32Effect (π.pc code 228) 3 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 228) (fun s => s.RIP = (π.pc code 228)) (shlR32Effect (π.pc code 228) 3 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 229) (cdqeEffect (π.pc code 229) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 229) (fun s => s.RIP = (π.pc code 229)) (cdqeEffect (π.pc code 229) 2) (Reg.operands [.gpr 0] [])) #v[65]
    (.terminate (.br ⟨.local 61, RegMap.args [(0, 67), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 220) (movzxR32M8Effect (π.pc code 220) 4 1 (.base 3 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 220) (ForAllInputs (DataLoadPre (π.pc code 220) (fun s => AddrMode.addr (.base 3 (.d8 0xfd)) s ((π.pc code 220) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 220) 4 1 (.base 3 (.d8 0xfd))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 221) (movR32R32Effect (π.pc code 221) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 221) (fun s => s.RIP = (π.pc code 221)) (movR32R32Effect (π.pc code 221) 2 2 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 222) (andR32Imm8Effect (π.pc code 222) 3 2 0x1f) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 222) (fun s => s.RIP = (π.pc code 222)) (andR32Imm8Effect (π.pc code 222) 3 2 0x1f) (Reg.operands [.gpr 2] [])) #v[57]
    (.terminate (.br ⟨.local 60, RegMap.args [(1, 55), (2, 59), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 216) (ForAllInputs (DataStorePre (π.pc code 216) (fun s => AddrMode.addr (.base 7 (.d8 0xfc)) s ((π.pc code 216) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 216) 15 (.base 7 (.d8 0xfc))) (Reg.operands [.gpr 15, .gpr 7] [])) #v[15, 7]
    (.letOp (n := 56) (.out (π.pc code 217) (movR32Imm32Effect (π.pc code 217) 5 2 0xffffffa0) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (movR32Imm32Effect (π.pc code 217) 5 2 0xffffffa0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 218) (ForAllInputs (DataStorePre (π.pc code 218) (fun s => AddrMode.addr (.base 7 (.d8 0xfb)) s ((π.pc code 218) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 218) (.base 7 (.d8 0xfb)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 79, RegMap.args [(1, 1), (2, 56), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 213) (movR64M64Effect (π.pc code 213) 8 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 213) (ForAllInputs (DataLoadPre (π.pc code 213) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 213) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 213) 8 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 214) (movR64R64Effect (π.pc code 214) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (movR64R64Effect (π.pc code 214) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 75, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 208) (movR32Imm32Effect (π.pc code 208) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (movR32Imm32Effect (π.pc code 208) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 209) (movR64R64Effect (π.pc code 209) 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 209) (fun s => s.RIP = (π.pc code 209)) (movR64R64Effect (π.pc code 209) 2 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 210) (xorR32R32Effect (π.pc code 210) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (xorR32R32Effect (π.pc code 210) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 211) (ForAllInputs (DataStorePre (π.pc code 211) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 211) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 211) 8 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 62) (.out (π.pc code 212) (callEffect (fun _ => (π.sym "__mremap")) (π.pc code 213)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 212) (ForAllInputs (DataPushPre (π.pc code 212))) (callEffect (fun _ => (π.sym "__mremap")) (π.pc code 213)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 213⟩) #v[]
    (.terminate (.call ⟨.fn "__mremap", RegMap.args [(0, 59), (1, 55), (2, 57), (3, 3), (4, 62), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 57, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 204) (ForAllInputs (DataStorePre (π.pc code 204) (fun s => AddrMode.addr (.base 2 (.d8 0xfc)) s ((π.pc code 204) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 204) 1 (.base 2 (.d8 0xfc))) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 56) (.out (π.pc code 205) (movR32Imm32Effect (π.pc code 205) 5 6 0xffffffa0) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (movR32Imm32Effect (π.pc code 205) 5 6 0xffffffa0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 206) (ForAllInputs (DataStorePre (π.pc code 206) (fun s => AddrMode.addr (.base 2 (.d8 0xfb)) s ((π.pc code 206) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 206) (.base 2 (.d8 0xfb)) 0x0) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 54, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (6, 56), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 198) (movzxR32M8Effect (π.pc code 198) 4 0 (.base 3 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 198) (ForAllInputs (DataLoadPre (π.pc code 198) (fun s => AddrMode.addr (.base 3 (.d8 0xfd)) s ((π.pc code 198) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 198) 4 0 (.base 3 (.d8 0xfd))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 199) (movR64R64Effect (π.pc code 199) 5 3) (EffectPart.reads (.reg (.gpr 5)) [.gpr 3] []) (.reg (.gpr 5))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (movR64R64Effect (π.pc code 199) 5 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 200) (andR32Imm8Effect (π.pc code 200) 3 0 0x1f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (andR32Imm8Effect (π.pc code 200) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 201) (addR32R32Effect (π.pc code 201) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6] []) (.reg (.gpr 0))) #v[59, 6]
    (.letOp (n := 62) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (addR32R32Effect (π.pc code 201) 2 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[59, 6]
    (.letOp (n := 63) (.exec (π.pc code 202) (ForAllInputs (DataStorePre (π.pc code 202) (fun s => AddrMode.addr (.base 3 (.d8 0xfd)) s ((π.pc code 202) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 202) 3 0 (.base 3 (.d8 0xfd))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[61, 3]
    (.terminate (.br ⟨.local 49, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 196) (movR32R32Effect (π.pc code 196) 2 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1] []) (.reg (.gpr 6))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (movR32R32Effect (π.pc code 196) 2 6 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 197) (shlR32Effect (π.pc code 197) 3 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (shlR32Effect (π.pc code 197) 3 6 5) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 54, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 190) (movR32R32Effect (π.pc code 190) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (movR32R32Effect (π.pc code 190) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 191) (negR32Effect (π.pc code 191) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (negR32Effect (π.pc code 191) 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 192) (cdqeEffect (π.pc code 192) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (cdqeEffect (π.pc code 192) 2) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 193) (ForAllInputs (DataStorePre (π.pc code 193) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 193) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 193) (.sib 2 (some 0) 0 .none) 0x0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 59]
    (.letOp (n := 62) (.out (π.pc code 194) (cmpR32Imm8Effect (π.pc code 194) 3 1 0x4) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 63) (.out (π.pc code 194) (cmpR32Imm8Effect (π.pc code 194) 3 1 0x4) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 64) (.out (π.pc code 194) (cmpR32Imm8Effect (π.pc code 194) 3 1 0x4) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 65) (.exec (π.pc code 194) (fun s => s.RIP = (π.pc code 194)) (cmpR32Imm8Effect (π.pc code 194) 3 1 0x4) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 66) (.pure (condOp 15)) #v[62, 63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 55, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 53, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (19, 62), (20, 63), (21, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 187) (xorR32R32Effect (π.pc code 187) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (xorR32R32Effect (π.pc code 187) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 188) (subR32R32Effect (π.pc code 188) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 12] []) (.reg (.gpr 1))) #v[1, 12]
    (.letOp (n := 58) (.out (π.pc code 188) (subR32R32Effect (π.pc code 188) 3 1 12) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 12] []) (.flag .ZF)) #v[1, 12]
    (.letOp (n := 59) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (subR32R32Effect (π.pc code 188) 3 1 12) (Reg.operands [.gpr 1, .gpr 12] [])) #v[1, 12]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 54, RegMap.args [(1, 57), (2, 2), (3, 3), (4, 4), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 52, RegMap.args [(1, 57), (2, 2), (3, 3), (4, 4), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 185) (addR32Imm8Effect (π.pc code 185) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (addR32Imm8Effect (π.pc code 185) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 44, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 176) (addR64Imm8Effect (π.pc code 176) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (addR64Imm8Effect (π.pc code 176) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 177) (movR64R64Effect (π.pc code 177) 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (movR64R64Effect (π.pc code 177) 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 178) (popR64Effect (π.pc code 178) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 178) (popR64Effect (π.pc code 178) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 178) (ForAllInputs (DataPopPre (π.pc code 178))) (popR64Effect (π.pc code 178) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 179) (popR64Effect (π.pc code 179) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 179) (popR64Effect (π.pc code 179) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 179) (ForAllInputs (DataPopPre (π.pc code 179))) (popR64Effect (π.pc code 179) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 180) (popR64Effect (π.pc code 180) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 180) (popR64Effect (π.pc code 180) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 180) (ForAllInputs (DataPopPre (π.pc code 180))) (popR64Effect (π.pc code 180) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 181) (popR64Effect (π.pc code 181) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 181) (popR64Effect (π.pc code 181) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 181) (ForAllInputs (DataPopPre (π.pc code 181))) (popR64Effect (π.pc code 181) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 182) (popR64Effect (π.pc code 182) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 182) (popR64Effect (π.pc code 182) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 182) (ForAllInputs (DataPopPre (π.pc code 182))) (popR64Effect (π.pc code 182) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 183) (popR64Effect (π.pc code 183) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 183) (popR64Effect (π.pc code 183) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 183) (ForAllInputs (DataPopPre (π.pc code 183))) (popR64Effect (π.pc code 183) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.letOp (n := 77) (.out (π.pc code 184) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[75]
    (.letOp (n := 78) (.out (π.pc code 184) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 184) (ForAllInputs (DataRetPre (π.pc code 184))) (retEffect) (Reg.operands [.gpr 4] [])) #v[75]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 78), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80) (some ⟨77, by decide⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 174) (movR64R64Effect (π.pc code 174) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (movR64R64Effect (π.pc code 174) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 175) (callEffect (fun _ => (π.sym "__libc_free")) (π.pc code 176)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 175) (ForAllInputs (DataPushPre (π.pc code 175))) (callEffect (fun _ => (π.sym "__libc_free")) (π.pc code 176)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 176⟩) #v[]
    (.terminate (.call ⟨.fn "__libc_free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 49, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 167) (subR64R64Effect (π.pc code 167) 13 3) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 3] []) (.reg (.gpr 13))) #v[13, 3]
    (.letOp (n := 56) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (subR64R64Effect (π.pc code 167) 13 3) (Reg.operands [.gpr 13, .gpr 3] [])) #v[13, 3]
    (.letOp (n := 57) (.out (π.pc code 168) (movR64R64Effect (π.pc code 168) 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (movR64R64Effect (π.pc code 168) 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 169) (movR64R64Effect (π.pc code 169) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (movR64R64Effect (π.pc code 169) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 170) (movR64R64Effect (π.pc code 170) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 170) (fun s => s.RIP = (π.pc code 170)) (movR64R64Effect (π.pc code 170) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 171) (cmpR64R64Effect (π.pc code 171) 13 12) (EffectPart.reads (.flag .CF) [.gpr 13, .gpr 12] []) (.flag .CF)) #v[55, 12]
    (.letOp (n := 64) (.out (π.pc code 171) (cmpR64R64Effect (π.pc code 171) 13 12) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 12] []) (.flag .ZF)) #v[55, 12]
    (.letOp (n := 65) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (cmpR64R64Effect (π.pc code 171) 13 12) (Reg.operands [.gpr 13, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 66) (.out (π.pc code 172) (atFlags (condHolds 6) (cmovR64R64Effect (π.pc code 172) 4 2 13)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 2))) #v[57, 55, 63, 64]
    (.letOp (n := 67) (.exec (π.pc code 172) (fun s => s.RIP = (π.pc code 172)) (atFlags (condHolds 6) (cmovR64R64Effect (π.pc code 172) 4 2 13)) (Reg.operands [.gpr 2, .gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[57, 55, 63, 64]
    (.letOp (n := 68) (.out (π.pc code 173) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 174)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 173) (ForAllInputs (DataPushPre (π.pc code 173))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 174)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.const ⟨64, π.pc code 174⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 66), (3, 3), (4, 68), (5, 5), (6, 61), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 48, kept := #v[], arity := rfl, guard := some (Fin.last 70) })))))))))))))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 164) (movR64R64Effect (π.pc code 164) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (movR64R64Effect (π.pc code 164) 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 165) (testR64R64Effect (π.pc code 165) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (testR64R64Effect (π.pc code 165) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 49, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 47, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 162) (movR64R64Effect (π.pc code 162) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 162) (fun s => s.RIP = (π.pc code 162)) (movR64R64Effect (π.pc code 162) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 163) (callEffect (fun _ => (π.sym "__libc_malloc_impl")) (π.pc code 164)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 163) (ForAllInputs (DataPushPre (π.pc code 163))) (callEffect (fun _ => (π.sym "__libc_malloc_impl")) (π.pc code 164)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 164⟩) #v[]
    (.terminate (.call ⟨.fn "__libc_malloc_impl", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 46, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 159) (movzxR32R8Effect (π.pc code 159) 4 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movzxR32R8Effect (π.pc code 159) 4 6 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 160) (cmpR32R32Effect (π.pc code 160) 2 6 0) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 0] []) (.flag .ZF)) #v[55, 0]
    (.letOp (n := 58) (.out (π.pc code 160) (cmpR32R32Effect (π.pc code 160) 2 6 0) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 0] []) (.flag .SF)) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 160) (cmpR32R32Effect (π.pc code 160) 2 6 0) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 0] []) (.flag .OF)) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (cmpR32R32Effect (π.pc code 160) 2 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.pure (condOp 14)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 51, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 155) (movsxdR64R32Effect (π.pc code 155) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (movsxdR64R32Effect (π.pc code 155) 3 8 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 156) (movzxR32M16Effect (π.pc code 156) 5 8 (.sib 9 (some 8) 1 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 9, .gpr 8] []) (.reg (.gpr 8))) #v[9, 55]
    (.letOp (n := 58) (.exec (π.pc code 156) (ForAllInputs (DataLoadPre (π.pc code 156) (fun s => AddrMode.addr (.sib 9 (some 8) 1 .none) s ((π.pc code 156) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 156) 5 8 (.sib 9 (some 8) 1 .none)) (Reg.operands [.gpr 9, .gpr 8] [])) #v[9, 55]
    (.letOp (n := 59) (.out (π.pc code 157) (cmpR64R64Effect (π.pc code 157) 8 7) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 7] []) (.flag .CF)) #v[57, 7]
    (.letOp (n := 60) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (cmpR64R64Effect (π.pc code 157) 8 7) (Reg.operands [.gpr 8, .gpr 7] [])) #v[57, 7]
    (.letOp (n := 61) (.out (π.pc code 158) (atFlags StatusFlags.CF (adcR32Imm8Effect (π.pc code 158) 3 0 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 0))) #v[0, 59]
    (.letOp (n := 62) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (atFlags StatusFlags.CF (adcR32Imm8Effect (π.pc code 158) 3 0 0x0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[0, 59]
    (.terminate (.br ⟨.local 44, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 153) (leaR32Effect (π.pc code 153) 4 0 (.base 8 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (leaR32Effect (π.pc code 153) 4 0 (.base 8 (.d8 0x3))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 154) (addR32Imm8Effect (π.pc code 154) 4 8 0x2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (addR32Imm8Effect (π.pc code 154) 4 8 0x2) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 43, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 139) (orR32R32Effect (π.pc code 139) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[0, 8]
    (.letOp (n := 56) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (orR32R32Effect (π.pc code 139) 3 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[0, 8]
    (.letOp (n := 57) (.out (π.pc code 140) (leaR32Effect (π.pc code 140) 4 8 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (leaR32Effect (π.pc code 140) 4 8 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 141) (notR32Effect (π.pc code 141) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (notR32Effect (π.pc code 141) 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 142) (andR32R32Effect (π.pc code 142) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (andR32R32Effect (π.pc code 142) 3 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 143) (leaR64Effect (π.pc code 143) 8 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (leaR64Effect (π.pc code 143) 8 (.rip (π.rel32 code 5))) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 144) (imulR32R32Imm32Effect (π.pc code 144) 6 0 0 0x76be629) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (imulR32R32Imm32Effect (π.pc code 144) 6 0 0 0x76be629) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 145) (shrR32Effect (π.pc code 145) 3 0 27) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (shrR32Effect (π.pc code 145) 3 0 27) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 146) (movsxR32M8Effect (π.pc code 146) 5 0 (.sib 8 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 0] []) (.reg (.gpr 0))) #v[63, 67]
    (.letOp (n := 70) (.exec (π.pc code 146) (ForAllInputs (DataLoadPre (π.pc code 146) (fun s => AddrMode.addr (.sib 8 (some 0) 0 .none) s ((π.pc code 146) + BitVec.ofNat 64 5)) 1)) (movsxR32M8Effect (π.pc code 146) 5 0 (.sib 8 (some 0) 0 .none)) (Reg.operands [.gpr 8, .gpr 0] [])) #v[63, 67]
    (.letOp (n := 71) (.out (π.pc code 147) (leaR32Effect (π.pc code 147) 8 8 (.abs (some 0) 2 0xfffffffc)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (leaR32Effect (π.pc code 147) 8 8 (.abs (some 0) 2 0xfffffffc)) (Reg.operands [.gpr 0] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 148) (leaR32Effect (π.pc code 148) 4 0 (.base 8 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (leaR32Effect (π.pc code 148) 4 0 (.base 8 (.d8 0x1))) (Reg.operands [.gpr 8] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 149) (movsxdR64R32Effect (π.pc code 149) 3 10 0) (EffectPart.reads (.reg (.gpr 10)) [.gpr 0] []) (.reg (.gpr 10))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (movsxdR64R32Effect (π.pc code 149) 3 10 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.letOp (n := 77) (.out (π.pc code 150) (movzxR32M16Effect (π.pc code 150) 5 10 (.sib 9 (some 10) 1 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 9, .gpr 10] []) (.reg (.gpr 10))) #v[9, 75]
    (.letOp (n := 78) (.exec (π.pc code 150) (ForAllInputs (DataLoadPre (π.pc code 150) (fun s => AddrMode.addr (.sib 9 (some 10) 1 .none) s ((π.pc code 150) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 150) 5 10 (.sib 9 (some 10) 1 .none)) (Reg.operands [.gpr 9, .gpr 10] [])) #v[9, 75]
    (.letOp (n := 79) (.out (π.pc code 151) (cmpR64R64Effect (π.pc code 151) 10 7) (EffectPart.reads (.flag .CF) [.gpr 10, .gpr 7] []) (.flag .CF)) #v[77, 7]
    (.letOp (n := 80) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (cmpR64R64Effect (π.pc code 151) 10 7) (Reg.operands [.gpr 10, .gpr 7] [])) #v[77, 7]
    (.letOp (n := 81) (.pure (condOp 3)) #v[79]
    (.terminate (.condBr (Fin.last 81) ⟨.local 43, RegMap.args [(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 71), (9, 9), (10, 77), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩ ⟨.local 42, RegMap.args [(0, 73), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 71), (9, 9), (10, 77), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 79), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 124) (leaR64Effect (π.pc code 124) 7 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (leaR64Effect (π.pc code 124) 7 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 125) (leaR64Effect (π.pc code 125) 9 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (leaR64Effect (π.pc code 125) 9 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 126) (movR32R32Effect (π.pc code 126) 3 8 7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movR32R32Effect (π.pc code 126) 3 8 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 127) (movR32R32Effect (π.pc code 127) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (movR32R32Effect (π.pc code 127) 2 0 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 128) (shrR32Effect (π.pc code 128) 3 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (shrR32Effect (π.pc code 128) 3 8 1) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 129) (shrR32Effect (π.pc code 129) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (shrR32Effect (π.pc code 129) 3 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 130) (orR32R32Effect (π.pc code 130) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (orR32R32Effect (π.pc code 130) 3 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[65, 63]
    (.letOp (n := 69) (.out (π.pc code 131) (movR32R32Effect (π.pc code 131) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (movR32R32Effect (π.pc code 131) 3 8 0) (Reg.operands [.gpr 0] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 132) (shrR32Effect (π.pc code 132) 4 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (shrR32Effect (π.pc code 132) 4 8 2) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 133) (orR32R32Effect (π.pc code 133) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[67, 71]
    (.letOp (n := 74) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (orR32R32Effect (π.pc code 133) 3 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[67, 71]
    (.letOp (n := 75) (.out (π.pc code 134) (movR32R32Effect (π.pc code 134) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (movR32R32Effect (π.pc code 134) 3 8 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.letOp (n := 77) (.out (π.pc code 135) (shrR32Effect (π.pc code 135) 4 8 4) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[75]
    (.letOp (n := 78) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (shrR32Effect (π.pc code 135) 4 8 4) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[75]
    (.letOp (n := 79) (.out (π.pc code 136) (orR32R32Effect (π.pc code 136) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[73, 77]
    (.letOp (n := 80) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (orR32R32Effect (π.pc code 136) 3 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[73, 77]
    (.letOp (n := 81) (.out (π.pc code 137) (movR32R32Effect (π.pc code 137) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[79]
    (.letOp (n := 82) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (movR32R32Effect (π.pc code 137) 3 8 0) (Reg.operands [.gpr 0] [])) #v[79]
    (.letOp (n := 83) (.out (π.pc code 138) (shrR32Effect (π.pc code 138) 4 8 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[81]
    (.letOp (n := 84) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (shrR32Effect (π.pc code 138) 4 8 8) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[81]
    (.terminate (.br ⟨.local 41, RegMap.args [(0, 79), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 83), (9, 57), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 119) (leaR64Effect (π.pc code 119) 7 (.sib 12 none 0 (.d8 0x3))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (leaR64Effect (π.pc code 119) 7 (.sib 12 none 0 (.d8 0x3))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 120) (movR64R64Effect (π.pc code 120) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (movR64R64Effect (π.pc code 120) 0 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 121) (shrR64Effect (π.pc code 121) 4 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (shrR64Effect (π.pc code 121) 4 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 122) (cmpR64Imm32Effect (π.pc code 122) 7 0x9f) (EffectPart.reads (.flag .CF) [.gpr 7] []) (.flag .CF)) #v[55]
    (.letOp (n := 62) (.out (π.pc code 122) (cmpR64Imm32Effect (π.pc code 122) 7 0x9f) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (cmpR64Imm32Effect (π.pc code 122) 7 0x9f) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 50, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 40, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (xorR32R32Effect (π.pc code 116) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (xorR32R32Effect (π.pc code 116) 2 5 5) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 117) (ForAllInputs (DataStorePre (π.pc code 117) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 117) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 117) 6 (.base 0 .none) 0xc) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 49, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 115) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 116)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 115) (ForAllInputs (DataPushPre (π.pc code 115))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 116)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 116⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 38, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b36 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 36)) 55⟩ { target := .local 36, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 112) (cmpM8Imm8Effect (π.pc code 112) 4 (.base 2 (.d8 0xfb)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 112) (ForAllInputs (DataLoadPre (π.pc code 112) (fun s => AddrMode.addr (.base 2 (.d8 0xfb)) s ((π.pc code 112) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 112) 4 (.base 2 (.d8 0xfb)) 0x0) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 63, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 36, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b34 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 34)) 55⟩ { target := .local 34, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (movR32M32LowEffect (π.pc code 108) 0 (.base 2 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 108) (ForAllInputs (DataLoadPre (π.pc code 108) (fun s => AddrMode.addr (.base 2 (.d8 0xfc)) s ((π.pc code 108) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 108) 0 (.base 2 (.d8 0xfc))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 109) (cmpR64Imm8Effect (π.pc code 109) 0 0x4) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 109) (cmpR64Imm8Effect (π.pc code 109) 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (cmpR64Imm8Effect (π.pc code 109) 0 0x4) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 35, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 34, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b32 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 32)) 55⟩ { target := .local 32, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 105) (cmpAlImm8Effect (π.pc code 105) 0x5) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (cmpAlImm8Effect (π.pc code 105) 0x5) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 33, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 32, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 103) (subR64Imm8Effect (π.pc code 103) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (subR64Imm8Effect (π.pc code 103) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 61, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b29 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 29)) 55⟩ { target := .local 29, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (movR64M64Effect (π.pc code 95) 0 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 95) (ForAllInputs (DataLoadPre (π.pc code 95) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 95) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 95) 0 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 96) (andRaxImm32Effect (π.pc code 96) 0xfffff000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (andRaxImm32Effect (π.pc code 96) 0xfffff000) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 97) (movR64R64Effect (π.pc code 97) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (movR64R64Effect (π.pc code 97) 1 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 98) (shrR64Effect (π.pc code 98) 4 1 4) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (shrR64Effect (π.pc code 98) 4 1 4) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 99) (subR64Imm8Effect (π.pc code 99) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (subR64Imm8Effect (π.pc code 99) 1 0x1) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 100) (cmpR64R64Effect (π.pc code 100) 1 2) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 2] []) (.flag .CF)) #v[63, 2]
    (.letOp (n := 66) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (cmpR64R64Effect (π.pc code 100) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[63, 2]
    (.letOp (n := 67) (.pure (condOp 3)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 80, RegMap.args [(0, 57), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 29, RegMap.args [(0, 57), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (cmpMImm32Effect (π.pc code 93) 8 64 (.base 5 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .CF) [.gpr 5] []) (.flag .CF)) #v[5]
    (.letOp (n := 56) (.out (π.pc code 93) (cmpMImm32Effect (π.pc code 93) 8 64 (.base 5 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 93) (ForAllInputs (DataLoadPre (π.pc code 93) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 93) + BitVec.ofNat 64 8)) 8)) (cmpMImm32Effect (π.pc code 93) 8 64 (.base 5 (.d8 0x20)) 0xfff) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 59, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 28, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b26 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 26)) 55⟩ { target := .local 26, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (notR32Effect (π.pc code 89) 2 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (notR32Effect (π.pc code 89) 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 90) (testR16Imm16Effect (π.pc code 90) 5 1 0xfc0) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (testR16Imm16Effect (π.pc code 90) 5 1 0xfc0) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 27, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 26, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 80) (addR64Imm8Effect (π.pc code 80) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (addR64Imm8Effect (π.pc code 80) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 81) (movR64R64Effect (π.pc code 81) 7 6) (EffectPart.reads (.reg (.gpr 7)) [.gpr 6] []) (.reg (.gpr 7))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movR64R64Effect (π.pc code 81) 7 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 82) (popR64Effect (π.pc code 82) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 82) (popR64Effect (π.pc code 82) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 82) (ForAllInputs (DataPopPre (π.pc code 82))) (popR64Effect (π.pc code 82) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 83) (popR64Effect (π.pc code 83) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 83) (popR64Effect (π.pc code 83) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 83) (ForAllInputs (DataPopPre (π.pc code 83))) (popR64Effect (π.pc code 83) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 84) (popR64Effect (π.pc code 84) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 84) (popR64Effect (π.pc code 84) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 84) (ForAllInputs (DataPopPre (π.pc code 84))) (popR64Effect (π.pc code 84) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 85) (popR64Effect (π.pc code 85) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 85) (popR64Effect (π.pc code 85) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 85) (ForAllInputs (DataPopPre (π.pc code 85))) (popR64Effect (π.pc code 85) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 86) (popR64Effect (π.pc code 86) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 86) (popR64Effect (π.pc code 86) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 86) (ForAllInputs (DataPopPre (π.pc code 86))) (popR64Effect (π.pc code 86) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 87) (popR64Effect (π.pc code 87) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 87) (popR64Effect (π.pc code 87) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 87) (ForAllInputs (DataPopPre (π.pc code 87))) (popR64Effect (π.pc code 87) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.terminate (.br ⟨.fn "__libc_malloc_impl", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b23 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 26, RegMap.args (entryMap (live 23)) 55⟩)

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (leaR32Effect (π.pc code 75) 3 0 (.base 7 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (leaR32Effect (π.pc code 75) 3 0 (.base 7 (.d8 0x1))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 76) (imulR32R32Effect (π.pc code 76) 3 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (imulR32R32Effect (π.pc code 76) 3 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 77) (cmpR32R32Effect (π.pc code 77) 2 2 0) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 0] []) (.flag .SF)) #v[2, 57]
    (.letOp (n := 60) (.out (π.pc code 77) (cmpR32R32Effect (π.pc code 77) 2 2 0) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 0] []) (.flag .OF)) #v[2, 57]
    (.letOp (n := 61) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (cmpR32R32Effect (π.pc code 77) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 57]
    (.letOp (n := 62) (.pure (condOp 12)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 27, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 23, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b21 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 21)) 55⟩ { target := .local 21, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (andR32Imm8Effect (π.pc code 67) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (andR32Imm8Effect (π.pc code 67) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 68) (leaR64Effect (π.pc code 68) 6 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (leaR64Effect (π.pc code 68) 6 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 69) (movzxR32M16Effect (π.pc code 69) 4 1 (.sib 6 (some 0) 1 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 0] []) (.reg (.gpr 1))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 69) (ForAllInputs (DataLoadPre (π.pc code 69) (fun s => AddrMode.addr (.sib 6 (some 0) 1 .none) s ((π.pc code 69) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 69) 4 1 (.sib 6 (some 0) 1 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 70) (movR32R32Effect (π.pc code 70) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (movR32R32Effect (π.pc code 70) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 71) (imulR32R32Effect (π.pc code 71) 3 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[61, 59]
    (.letOp (n := 64) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (imulR32R32Effect (π.pc code 71) 3 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[61, 59]
    (.letOp (n := 65) (.out (π.pc code 72) (cmpR32R32Effect (π.pc code 72) 2 2 0) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 0] []) (.flag .SF)) #v[2, 63]
    (.letOp (n := 66) (.out (π.pc code 72) (cmpR32R32Effect (π.pc code 72) 2 2 0) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 0] []) (.flag .OF)) #v[2, 63]
    (.letOp (n := 67) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (cmpR32R32Effect (π.pc code 72) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 63]
    (.letOp (n := 68) (.pure (condOp 13)) #v[65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 22, RegMap.args [(0, 63), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 21, RegMap.args [(0, 63), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (movzxR32M16Effect (π.pc code 61) 4 1 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 61) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 61) 4 1 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 62) (movR32R32Effect (π.pc code 62) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (movR32R32Effect (π.pc code 62) 2 0 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 63) (shrR16Effect (π.pc code 63) 4 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (shrR16Effect (π.pc code 63) 4 0 6) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 64) (andR32Imm8Effect (π.pc code 64) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (andR32Imm8Effect (π.pc code 64) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 65) (cmpAlImm8Effect (π.pc code 65) 0x2f) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 65) (cmpAlImm8Effect (π.pc code 65) 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (cmpAlImm8Effect (π.pc code 65) 0x2f) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 66) (.pure (condOp 7)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 25, RegMap.args [(0, 61), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 20, RegMap.args [(0, 61), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b18 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 18)) 55⟩ { target := .local 18, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movR64R64Effect (π.pc code 55) 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR64R64Effect (π.pc code 55) 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 56) (movR64M64Effect (π.pc code 56) 6 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 56) (ForAllInputs (DataLoadPre (π.pc code 56) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 56) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 56) 6 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 57) (andRaxImm32Effect (π.pc code 57) 0xfffff000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (andRaxImm32Effect (π.pc code 57) 0xfffff000) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 58) (cmpMREffect (π.pc code 58) 3 64 6 (.base 0 .none)) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 0] []) (.flag .ZF)) #v[57, 59]
    (.letOp (n := 62) (.exec (π.pc code 58) (ForAllInputs (DataLoadPre (π.pc code 58) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 58) + BitVec.ofNat 64 3)) 8)) (cmpMREffect (π.pc code 58) 3 64 6 (.base 0 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[57, 59]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 19, RegMap.args [(0, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 18, RegMap.args [(0, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b16 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 16)) 55⟩ { target := .local 16, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (movR32M32LowEffect (π.pc code 51) 0 (.base 5 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 51) (ForAllInputs (DataLoadPre (π.pc code 51) (fun s => AddrMode.addr (.base 5 (.d8 0x1c)) s ((π.pc code 51) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 51) 0 (.base 5 (.d8 0x1c))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 52) (btR32R32Effect (π.pc code 52) 3 0 6) (Reg.operands [.gpr 0, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .CF)) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (btR32R32Effect (π.pc code 52) 3 0 6) (Reg.operands [.gpr 0, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 6]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 17, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 16, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b14 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 14)) 55⟩ { target := .local 14, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR32M32LowEffect (π.pc code 47) 0 (.base 5 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.base 5 (.d8 0x18)) s ((π.pc code 47) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 47) 0 (.base 5 (.d8 0x18))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 48) (btR32R32Effect (π.pc code 48) 3 0 6) (Reg.operands [.gpr 0, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .CF)) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (btR32R32Effect (π.pc code 48) 3 0 6) (Reg.operands [.gpr 0, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 6]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 15, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 12)) 55⟩ { target := .local 12, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (movzxR32M8Effect (π.pc code 42) 4 1 (.base 5 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.base 5 (.d8 0x20)) s ((π.pc code 42) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 42) 4 1 (.base 5 (.d8 0x20))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 43) (andR32Imm8Effect (π.pc code 43) 3 1 0x1f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (andR32Imm8Effect (π.pc code 43) 3 1 0x1f) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 44) (cmpR32R32Effect (π.pc code 44) 2 7 1) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 1] []) (.flag .ZF)) #v[7, 57]
    (.letOp (n := 60) (.out (π.pc code 44) (cmpR32R32Effect (π.pc code 44) 2 7 1) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 1] []) (.flag .SF)) #v[7, 57]
    (.letOp (n := 61) (.out (π.pc code 44) (cmpR32R32Effect (π.pc code 44) 2 7 1) (EffectPart.reads (.flag .OF) [.gpr 7, .gpr 1] []) (.flag .OF)) #v[7, 57]
    (.letOp (n := 62) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (cmpR32R32Effect (π.pc code 44) 2 7 1) (Reg.operands [.gpr 7, .gpr 1] [])) #v[7, 57]
    (.letOp (n := 63) (.pure (condOp 14)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 13, RegMap.args [(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 12, RegMap.args [(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b10 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 10)) 55⟩ { target := .local 10, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movR32R32Effect (π.pc code 32) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR32R32Effect (π.pc code 32) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 34) (shlR32Effect (π.pc code 34) 3 1 4) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (shlR32Effect (π.pc code 34) 3 1 4) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 35) (movsxdR64R32Effect (π.pc code 35) 3 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movsxdR64R32Effect (π.pc code 35) 3 1 1) (Reg.operands [.gpr 1] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 36) (subR64R64Effect (π.pc code 36) 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (subR64R64Effect (π.pc code 36) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 37) (movR64M64Effect (π.pc code 37) 5 (.base 0 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.base 0 (.d8 0xf0)) s ((π.pc code 37) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 37) 5 (.base 0 (.d8 0xf0))) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 38) (leaR64Effect (π.pc code 38) 1 (.base 0 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (leaR64Effect (π.pc code 38) 1 (.base 0 (.d8 0xf0))) (Reg.operands [.gpr 0] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 39) (cmpR64M64Effect (π.pc code 39) 1 (.base 5 (.d8 0x10))) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 5] []) (.flag .ZF)) #v[67, 65]
    (.letOp (n := 70) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.base 5 (.d8 0x10)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 8)) (cmpR64M64Effect (π.pc code 39) 1 (.base 5 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 5] [])) #v[67, 65]
    (.letOp (n := 71) (.pure (condOp 4)) #v[69]
    (.terminate (.condBr (Fin.last 71) ⟨.local 11, RegMap.args [(0, 63), (1, 67), (2, 2), (3, 3), (4, 4), (5, 65), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ ⟨.local 10, RegMap.args [(0, 63), (1, 67), (2, 2), (3, 3), (4, 4), (5, 65), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b8 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 8)) 55⟩ { target := .local 8, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movsxdR64M32Effect (π.pc code 28) 4 2 (.base 3 (.d8 0xf8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 28) (ForAllInputs (DataLoadPre (π.pc code 28) (fun s => AddrMode.addr (.base 3 (.d8 0xf8)) s ((π.pc code 28) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 28) 4 2 (.base 3 (.d8 0xf8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 29) (cmpR32Imm32Effect (π.pc code 29) 6 2 0xffff) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 29) (cmpR32Imm32Effect (π.pc code 29) 6 2 0xffff) (EffectPart.reads (.flag .SF) [.gpr 2] []) (.flag .SF)) #v[55]
    (.letOp (n := 59) (.out (π.pc code 29) (cmpR32Imm32Effect (π.pc code 29) 6 2 0xffff) (EffectPart.reads (.flag .OF) [.gpr 2] []) (.flag .OF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cmpR32Imm32Effect (π.pc code 29) 6 2 0xffff) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 9, RegMap.args [(2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 8, RegMap.args [(2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b6 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 6)) 55⟩ { target := .local 6, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (testR32R32Effect (π.pc code 25) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (testR32R32Effect (π.pc code 25) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 6, RegMap.args [(2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movzxR32M8Effect (π.pc code 17) 4 0 (.base 3 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 3 (.d8 0xfd)) s ((π.pc code 17) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 17) 4 0 (.base 3 (.d8 0xfd))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 18) (movzxR32M16Effect (π.pc code 18) 4 2 (.base 3 (.d8 0xfe))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 18) (ForAllInputs (DataLoadPre (π.pc code 18) (fun s => AddrMode.addr (.base 3 (.d8 0xfe)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 18) 4 2 (.base 3 (.d8 0xfe))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 19) (movR32R32Effect (π.pc code 19) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32R32Effect (π.pc code 19) 2 6 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 20) (movR32R32Effect (π.pc code 20) 2 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32R32Effect (π.pc code 20) 2 7 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 21) (andR32Imm8Effect (π.pc code 21) 3 6 0x1f) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (andR32Imm8Effect (π.pc code 21) 3 6 0x1f) (Reg.operands [.gpr 6] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 22) (andR32Imm8Effect (π.pc code 22) 3 7 0x1f) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (andR32Imm8Effect (π.pc code 22) 3 7 0x1f) (Reg.operands [.gpr 7] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 23) (cmpM8Imm8Effect (π.pc code 23) 4 (.base 3 (.d8 0xfc)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 68) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.base 3 (.d8 0xfc)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 23) 4 (.base 3 (.d8 0xfc)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 69) (.pure (condOp 4)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 9, RegMap.args [(0, 55), (2, 57), (3, 3), (4, 4), (6, 63), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 5, RegMap.args [(0, 55), (2, 57), (3, 3), (4, 4), (6, 63), (7, 65), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b3 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 3)) 55⟩ { target := .local 3, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 14) (testR8Imm8Effect (π.pc code 14) 7 0xf) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (testR8Imm8Effect (π.pc code 14) 7 0xf) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(3, 55), (4, 4), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(3, 55), (4, 4), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64Imm64Effect (π.pc code 10) 0 0x7fffffffffffeffe) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64Imm64Effect (π.pc code 10) 0 0x7fffffffffffeffe) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 11) (cmpR64R64Effect (π.pc code 11) 0 6) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 6] []) (.flag .CF)) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR64R64Effect (π.pc code 11) 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.pure (condOp 2)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 37, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[61, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 69) (.out (π.pc code 7) (subR64Imm8Effect (π.pc code 7) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm8Effect (π.pc code 7) 4 0x18) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 8) (testR64R64Effect (π.pc code 8) 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[7, 7]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (testR64R64Effect (π.pc code 8) 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 73) (.pure (condOp 4)) #v[71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (19, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) .nil .nil) .nil) (.node (b47 π) (.node (b79 π) .nil .nil) .nil)) (.node (b23 π) (.node
    (b39 π) (.node (b71 π) .nil .nil) .nil) (.node (b55 π) .nil .nil))) (.node (b11 π) (.node
    (b19 π) (.node (b35 π) (.node (b67 π) .nil .nil) .nil) (.node (b51 π) .nil .nil)) (.node
    (b27 π) (.node (b43 π) (.node (b75 π) .nil .nil) .nil) (.node (b59 π) .nil .nil)))) (.node
    (b5 π) (.node (b9 π) (.node (b17 π) (.node (b33 π) (.node (b65 π) .nil .nil) .nil) (.node
    (b49 π) (.node (b81 π) .nil .nil) .nil)) (.node (b25 π) (.node (b41 π) (.node
    (b73 π) .nil .nil) .nil) (.node (b57 π) .nil .nil))) (.node (b13 π) (.node (b21 π) (.node
    (b37 π) (.node (b69 π) .nil .nil) .nil) (.node (b53 π) .nil .nil)) (.node (b29 π) (.node
    (b45 π) (.node (b77 π) .nil .nil) .nil) (.node (b61 π) .nil .nil))))) (.node (b2 π) (.node
    (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) (.node (b64 π) .nil .nil) .nil) (.node
    (b48 π) (.node (b80 π) .nil .nil) .nil)) (.node (b24 π) (.node (b40 π) (.node
    (b72 π) .nil .nil) .nil) (.node (b56 π) .nil .nil))) (.node (b12 π) (.node (b20 π) (.node
    (b36 π) (.node (b68 π) .nil .nil) .nil) (.node (b52 π) .nil .nil)) (.node (b28 π) (.node
    (b44 π) (.node (b76 π) .nil .nil) .nil) (.node (b60 π) .nil .nil)))) (.node (b6 π) (.node
    (b10 π) (.node (b18 π) (.node (b34 π) (.node (b66 π) .nil .nil) .nil) (.node
    (b50 π) .nil .nil)) (.node (b26 π) (.node (b42 π) (.node (b74 π) .nil .nil) .nil) (.node
    (b58 π) .nil .nil))) (.node (b14 π) (.node (b22 π) (.node (b38 π) (.node
    (b70 π) .nil .nil) .nil) (.node (b54 π) .nil .nil)) (.node (b30 π) (.node (b46 π) (.node
    (b78 π) .nil .nil) .nil) (.node (b62 π) .nil .nil))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__libc_realloc", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x411b57 : Nat := 0
noncomputable abbrev block_0x411b71 : Nat := 1
noncomputable abbrev block_0x411b84 : Nat := 2
noncomputable abbrev block_0x411b8d : Nat := 3
noncomputable abbrev block_0x411b8e : Nat := 4
noncomputable abbrev block_0x411ba6 : Nat := 5
noncomputable abbrev block_0x411baa : Nat := 6
noncomputable abbrev block_0x411bab : Nat := 7
noncomputable abbrev block_0x411bb7 : Nat := 8
noncomputable abbrev block_0x411bb8 : Nat := 9
noncomputable abbrev block_0x411bd4 : Nat := 10
noncomputable abbrev block_0x411bd5 : Nat := 11
noncomputable abbrev block_0x411be0 : Nat := 12
noncomputable abbrev block_0x411be1 : Nat := 13
noncomputable abbrev block_0x411be9 : Nat := 14
noncomputable abbrev block_0x411bea : Nat := 15
noncomputable abbrev block_0x411bf2 : Nat := 16
noncomputable abbrev block_0x411bf3 : Nat := 17
noncomputable abbrev block_0x411c08 : Nat := 18
noncomputable abbrev block_0x411c09 : Nat := 19
noncomputable abbrev block_0x411c1a : Nat := 20
noncomputable abbrev block_0x411c31 : Nat := 21
noncomputable abbrev block_0x411c41 : Nat := 22
noncomputable abbrev block_0x411c4b : Nat := 23
noncomputable abbrev block_0x411c4d : Nat := 24
noncomputable abbrev block_0x411c63 : Nat := 25
noncomputable abbrev block_0x411c6c : Nat := 26
noncomputable abbrev block_0x411c6d : Nat := 27
noncomputable abbrev block_0x411c7b : Nat := 28
noncomputable abbrev block_0x411c99 : Nat := 29
noncomputable abbrev block_0x411cc5 : Nat := 30
noncomputable abbrev block_0x411cce : Nat := 31
noncomputable abbrev block_0x411cd2 : Nat := 32
noncomputable abbrev block_0x411cd3 : Nat := 33
noncomputable abbrev block_0x411cdc : Nat := 34
noncomputable abbrev block_0x411cdd : Nat := 35
noncomputable abbrev block_0x411ce7 : Nat := 36
noncomputable abbrev block_0x411ced : Nat := 37
noncomputable abbrev block_0x411cf2 : Nat := 38
noncomputable abbrev block_0x411cff : Nat := 39
noncomputable abbrev block_0x411d18 : Nat := 40
noncomputable abbrev block_0x411d4c : Nat := 41
noncomputable abbrev block_0x411d86 : Nat := 42
noncomputable abbrev block_0x411d8e : Nat := 43
noncomputable abbrev block_0x411d9c : Nat := 44
noncomputable abbrev block_0x411da4 : Nat := 45
noncomputable abbrev block_0x411dac : Nat := 46
noncomputable abbrev block_0x411db4 : Nat := 47
noncomputable abbrev block_0x411dcc : Nat := 48
noncomputable abbrev block_0x411dd4 : Nat := 49
noncomputable abbrev block_0x411de6 : Nat := 50
noncomputable abbrev block_0x411deb : Nat := 51
noncomputable abbrev block_0x411df2 : Nat := 52
noncomputable abbrev block_0x411e01 : Nat := 53
noncomputable abbrev block_0x411e06 : Nat := 54
noncomputable abbrev block_0x411e17 : Nat := 55
noncomputable abbrev block_0x411e25 : Nat := 56
noncomputable abbrev block_0x411e39 : Nat := 57
noncomputable abbrev block_0x411e46 : Nat := 58
noncomputable abbrev block_0x411e58 : Nat := 59
noncomputable abbrev block_0x411e61 : Nat := 60
noncomputable abbrev block_0x411e7c : Nat := 61
noncomputable abbrev block_0x411e9f : Nat := 62
noncomputable abbrev block_0x411ea2 : Nat := 63
noncomputable abbrev block_0x411ead : Nat := 64
noncomputable abbrev block_0x411eae : Nat := 65
noncomputable abbrev block_0x411ebb : Nat := 66
noncomputable abbrev block_0x411ebc : Nat := 67
noncomputable abbrev block_0x411ec1 : Nat := 68
noncomputable abbrev block_0x411ec2 : Nat := 69
noncomputable abbrev block_0x411ee4 : Nat := 70
noncomputable abbrev block_0x411ef1 : Nat := 71
noncomputable abbrev block_0x411efb : Nat := 72
noncomputable abbrev block_0x411f04 : Nat := 73
noncomputable abbrev block_0x411f05 : Nat := 74
noncomputable abbrev block_0x411f35 : Nat := 75
noncomputable abbrev block_0x411f3f : Nat := 76
noncomputable abbrev block_0x411f76 : Nat := 77
noncomputable abbrev block_0x411f8b : Nat := 78
noncomputable abbrev block_0x411f91 : Nat := 79
noncomputable abbrev block_0x411fa2 : Nat := 80
noncomputable abbrev block_0x411fb5 : Nat := 81

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 82 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 82 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__libc_realloc
