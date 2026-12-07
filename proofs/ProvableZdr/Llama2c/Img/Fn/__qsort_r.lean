/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bsf
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shld
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Shrd
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__qsort_r

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x48, 0x0F, 0xAF, 0xF2, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x81,
    0xEC, 0x48, 0x03, 0x00, 0x00, 0x48, 0x89, 0x4C, 0x24, 0x08, 0x4C, 0x89, 0x44, 0x24, 0x10, 0x48,
    0x85, 0xF6, 0x0F, 0x84, 0x1F, 0x03, 0x00, 0x00, 0x66, 0x48, 0x0F, 0x6E, 0xC2, 0x48, 0x89, 0xF0,
    0x49, 0x89, 0xD6, 0x48, 0x29, 0xD0, 0x66, 0x0F, 0x6C, 0xC0, 0x48, 0x8D, 0x54, 0x24, 0x50, 0x4D,
    0x89, 0xF0, 0x48, 0x8D, 0x2C, 0x07, 0x0F, 0x29, 0x44, 0x24, 0x40, 0x4C, 0x89, 0xF0, 0x66, 0x66,
    0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x89, 0xC1, 0x49, 0x8D, 0x04, 0x06, 0x48, 0x83, 0xC2, 0x08, 0x4C, 0x01, 0xC0, 0x49, 0x89,
    0xC8, 0x48, 0x89, 0x42, 0xF8, 0x48, 0x39, 0xF0, 0x72, 0xE6, 0x48, 0x8D, 0x44, 0x24, 0x30, 0x45,
    0x31, 0xED, 0xBB, 0x01, 0x00, 0x00, 0x00, 0x41, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x44,
    0x24, 0x18, 0x4C, 0x8D, 0x7C, 0x24, 0x40, 0xEB, 0x68, 0x48, 0x8B, 0x4C, 0x24, 0x10, 0x48, 0x8B,
    0x54, 0x24, 0x08, 0x45, 0x89, 0xD0, 0x4D, 0x89, 0xF9, 0x4C, 0x89, 0xF6, 0x44, 0x89, 0x54, 0x24,
    0x2C, 0x48, 0x89, 0x7C, 0x24, 0x20, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x44, 0x8B, 0x54, 0x24, 0x2C,
    0x48, 0x8B, 0x7C, 0x24, 0x20, 0xE9, 0xA1, 0x00, 0x00, 0x00, 0x41, 0x83, 0xFC, 0x3F, 0x0F, 0x8F,
    0xFE, 0x00, 0x00, 0x00, 0xB9, 0x40, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDA, 0x4C, 0x89, 0xE8, 0x41,
    0xBA, 0x01, 0x00, 0x00, 0x00, 0x44, 0x29, 0xE1, 0x48, 0xD3, 0xEA, 0x44, 0x89, 0xE1, 0x48, 0xD3,
    0xE0, 0x48, 0xD3, 0xE3, 0x48, 0x09, 0xD0, 0x48, 0x83, 0xCB, 0x01, 0x49, 0x89, 0xC5, 0x4C, 0x01,
    0xF7, 0x48, 0x39, 0xEF, 0x0F, 0x83, 0xE9, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDA, 0x48, 0xF7, 0xD2,
    0x83, 0xE2, 0x03, 0x74, 0x75, 0x45, 0x8D, 0x62, 0xFF, 0x48, 0x89, 0xEA, 0x49, 0x63, 0xCC, 0x48,
    0x29, 0xFA, 0x48, 0x39, 0x54, 0xCC, 0x40, 0x0F, 0x82, 0x6C, 0xFF, 0xFF, 0xFF, 0x48, 0x89, 0x5C,
    0x24, 0x30, 0x45, 0x89, 0xD1, 0x4C, 0x89, 0xF6, 0x4C, 0x89, 0x6C, 0x24, 0x38, 0x41, 0x57, 0x6A,
    0x00, 0x4C, 0x8B, 0x44, 0x24, 0x28, 0x48, 0x8B, 0x4C, 0x24, 0x20, 0x48, 0x8B, 0x54, 0x24, 0x18,
    0x44, 0x89, 0x54, 0x24, 0x3C, 0x48, 0x89, 0x7C, 0x24, 0x30, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x59,
    0x5E, 0x48, 0x8B, 0x7C, 0x24, 0x20, 0x44, 0x8B, 0x54, 0x24, 0x2C, 0x41, 0x83, 0xFA, 0x01, 0x0F,
    0x85, 0x55, 0xFF, 0xFF, 0xFF, 0x4C, 0x01, 0xF7, 0x49, 0x0F, 0xA4, 0xDD, 0x01, 0x45, 0x31, 0xD2,
    0x48, 0x8D, 0x5C, 0x1B, 0x01, 0x48, 0x39, 0xEF, 0x73, 0x69, 0x48, 0x8B, 0x54, 0x24, 0x08, 0x48,
    0x8B, 0x4C, 0x24, 0x10, 0x45, 0x89, 0xD0, 0x4D, 0x89, 0xF9, 0x4C, 0x89, 0xF6, 0x44, 0x89, 0x54,
    0x24, 0x2C, 0x48, 0x89, 0x7C, 0x24, 0x20, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xEA, 0x44,
    0x8B, 0x54, 0x24, 0x2C, 0x48, 0x8B, 0x7C, 0x24, 0x20, 0x48, 0x0F, 0xA4, 0xDA, 0x3E, 0x49, 0xC1,
    0xED, 0x02, 0x48, 0x89, 0xD3, 0x41, 0x83, 0xC2, 0x02, 0x48, 0x83, 0xCB, 0x01, 0xE9, 0x2C, 0xFF,
    0xFF, 0xFF, 0x41, 0x8D, 0x4A, 0xBF, 0x4C, 0x01, 0xF7, 0x41, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x48,
    0xD3, 0xE3, 0x49, 0x89, 0xDD, 0xBB, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xEF, 0x0F, 0x82, 0x22,
    0xFF, 0xFF, 0xFF, 0x48, 0x89, 0x5C, 0x24, 0x30, 0x45, 0x89, 0xD1, 0x4C, 0x89, 0xF6, 0x4C, 0x89,
    0x6C, 0x24, 0x38, 0x41, 0x57, 0x6A, 0x00, 0x4C, 0x8B, 0x44, 0x24, 0x28, 0x48, 0x8B, 0x4C, 0x24,
    0x20, 0x48, 0x8B, 0x54, 0x24, 0x18, 0x44, 0x89, 0x54, 0x24, 0x3C, 0x48, 0x89, 0x7C, 0x24, 0x30,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x58, 0x5A, 0x48, 0x8B, 0x7C, 0x24, 0x20, 0x44, 0x8B, 0x54, 0x24,
    0x2C, 0xE9, 0x3E, 0x01, 0x00, 0x00, 0x41, 0x89, 0xEA, 0x4C, 0x89, 0xE7, 0x41, 0x83, 0xFA, 0x01,
    0x0F, 0x8E, 0xBE, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDA, 0x48, 0xC1, 0xE3, 0x02, 0x41, 0x8D, 0x6A,
    0xFE, 0x45, 0x8D, 0x4A, 0xFF, 0x4C, 0x0F, 0xAC, 0xEA, 0x3E, 0x48, 0xD1, 0xEB, 0x49, 0x89, 0xFC,
    0x4C, 0x89, 0xF6, 0x49, 0x89, 0xD5, 0x48, 0x83, 0xF3, 0x03, 0x48, 0xC1, 0xE2, 0x3F, 0x4D, 0x29,
    0xF4, 0x48, 0x09, 0xD3, 0x48, 0x63, 0xD5, 0x48, 0x8B, 0x44, 0xD4, 0x40, 0x4C, 0x89, 0xEA, 0x48,
    0x89, 0x5C, 0x24, 0x30, 0x48, 0xD1, 0xEA, 0x48, 0x89, 0x54, 0x24, 0x38, 0x4C, 0x01, 0xF0, 0x41,
    0x57, 0x48, 0x29, 0xC7, 0x6A, 0x01, 0x4C, 0x8B, 0x44, 0x24, 0x28, 0x48, 0x8B, 0x4C, 0x24, 0x20,
    0x48, 0x8B, 0x54, 0x24, 0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xE8, 0x48, 0x89, 0xDE,
    0x48, 0x8D, 0x5C, 0x1B, 0x01, 0x48, 0xC1, 0xEE, 0x3F, 0x48, 0x83, 0xE0, 0xFE, 0x48, 0x89, 0x5C,
    0x24, 0x40, 0x41, 0x89, 0xE9, 0x48, 0x09, 0xF0, 0x4C, 0x89, 0xE7, 0x4C, 0x89, 0xF6, 0x48, 0x89,
    0x44, 0x24, 0x48, 0x49, 0x89, 0xC5, 0x41, 0x57, 0x6A, 0x01, 0x4C, 0x8B, 0x44, 0x24, 0x38, 0x48,
    0x8B, 0x4C, 0x24, 0x30, 0x48, 0x8B, 0x54, 0x24, 0x28, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83,
    0xC4, 0x20, 0x83, 0xFD, 0x01, 0x0F, 0x85, 0x3B, 0xFF, 0xFF, 0xFF, 0x41, 0xBA, 0x01, 0x00, 0x00,
    0x00, 0x4C, 0x89, 0xE7, 0x48, 0x8D, 0x53, 0xFF, 0x48, 0x0F, 0xBC, 0xD2, 0x89, 0xD6, 0x85, 0xD2,
    0x75, 0x0E, 0x49, 0x0F, 0xBC, 0xD5, 0x83, 0xC2, 0x40, 0x89, 0xD6, 0x83, 0xFA, 0x40, 0x74, 0x51,
    0x41, 0x01, 0xF2, 0x83, 0xFA, 0x3F, 0x76, 0x31, 0x4C, 0x89, 0xEB, 0x8D, 0x4A, 0xC0, 0x4C, 0x29,
    0xF7, 0x45, 0x31, 0xED, 0x48, 0xD3, 0xEB, 0x41, 0x83, 0xFA, 0x01, 0x0F, 0x85, 0xFB, 0xFE, 0xFF,
    0xFF, 0x48, 0x83, 0xFB, 0x01, 0x75, 0xBD, 0x48, 0x81, 0xC4, 0x48, 0x03, 0x00, 0x00, 0x5B, 0x5D,
    0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0xB9, 0x40, 0x00, 0x00, 0x00, 0x29, 0xD1,
    0x4C, 0x89, 0xEA, 0x48, 0xD3, 0xE2, 0x89, 0xF1, 0x48, 0xD3, 0xEB, 0x49, 0xD3, 0xED, 0x48, 0x09,
    0xD3, 0x4C, 0x29, 0xF7, 0x41, 0x83, 0xFA, 0x01, 0x0F, 0x85, 0xBE, 0xFE, 0xFF, 0xFF, 0x48, 0x83,
    0xFB, 0x01, 0x75, 0x80, 0x4D, 0x85, 0xED, 0x0F, 0x85, 0x77, 0xFF, 0xFF, 0xFF, 0xEB, 0xB8]
  instrs := [(0x0, 2), (0x2, 4), (0x6, 2), (0x8, 2), (0xa, 2), (0xc, 1), (0xd, 1), (0xe, 7),
    (0x15, 5), (0x1a, 5), (0x1f, 3), (0x22, 6), (0x28, 5), (0x2d, 3), (0x30, 3), (0x33, 3),
    (0x36, 4), (0x3a, 5), (0x3f, 3), (0x42, 4), (0x46, 5), (0x4b, 3), (0x4e, 11), (0x59, 7),
    (0x60, 3), (0x63, 4), (0x67, 4), (0x6b, 3), (0x6e, 3), (0x71, 4), (0x75, 3), (0x78, 2),
    (0x7a, 5), (0x7f, 3), (0x82, 5), (0x87, 6), (0x8d, 5), (0x92, 5), (0x97, 2), (0x99, 5),
    (0x9e, 5), (0xa3, 3), (0xa6, 3), (0xa9, 3), (0xac, 5), (0xb1, 5), (0xb6, 5), (0xbb, 5),
    (0xc0, 5), (0xc5, 5), (0xca, 4), (0xce, 6), (0xd4, 5), (0xd9, 3), (0xdc, 3), (0xdf, 6),
    (0xe5, 3), (0xe8, 3), (0xeb, 3), (0xee, 3), (0xf1, 3), (0xf4, 3), (0xf7, 4), (0xfb, 3),
    (0xfe, 3), (0x101, 3), (0x104, 6), (0x10a, 3), (0x10d, 3), (0x110, 3), (0x113, 2), (0x115, 4),
    (0x119, 3), (0x11c, 3), (0x11f, 3), (0x122, 5), (0x127, 6), (0x12d, 5), (0x132, 3), (0x135, 3),
    (0x138, 5), (0x13d, 2), (0x13f, 2), (0x141, 5), (0x146, 5), (0x14b, 5), (0x150, 5), (0x155, 5),
    (0x15a, 5), (0x15f, 1), (0x160, 1), (0x161, 5), (0x166, 5), (0x16b, 4), (0x16f, 6), (0x175, 3),
    (0x178, 5), (0x17d, 3), (0x180, 5), (0x185, 3), (0x188, 2), (0x18a, 5), (0x18f, 5), (0x194, 3),
    (0x197, 3), (0x19a, 3), (0x19d, 5), (0x1a2, 5), (0x1a7, 5), (0x1ac, 3), (0x1af, 5), (0x1b4, 5),
    (0x1b9, 5), (0x1be, 4), (0x1c2, 3), (0x1c5, 4), (0x1c9, 4), (0x1cd, 5), (0x1d2, 4), (0x1d6, 3),
    (0x1d9, 6), (0x1df, 3), (0x1e2, 3), (0x1e5, 5), (0x1ea, 3), (0x1ed, 6), (0x1f3, 5), (0x1f8, 3),
    (0x1fb, 3), (0x1fe, 5), (0x203, 2), (0x205, 2), (0x207, 5), (0x20c, 5), (0x211, 5), (0x216, 5),
    (0x21b, 5), (0x220, 5), (0x225, 1), (0x226, 1), (0x227, 5), (0x22c, 5), (0x231, 5), (0x236, 3),
    (0x239, 3), (0x23c, 4), (0x240, 6), (0x246, 3), (0x249, 4), (0x24d, 4), (0x251, 4), (0x255, 5),
    (0x25a, 3), (0x25d, 3), (0x260, 3), (0x263, 3), (0x266, 4), (0x26a, 4), (0x26e, 3), (0x271, 3),
    (0x274, 3), (0x277, 5), (0x27c, 3), (0x27f, 5), (0x284, 3), (0x287, 5), (0x28c, 3), (0x28f, 2),
    (0x291, 3), (0x294, 2), (0x296, 5), (0x29b, 5), (0x2a0, 5), (0x2a5, 5), (0x2aa, 3), (0x2ad, 3),
    (0x2b0, 5), (0x2b5, 4), (0x2b9, 4), (0x2bd, 5), (0x2c2, 3), (0x2c5, 3), (0x2c8, 3), (0x2cb, 3),
    (0x2ce, 5), (0x2d3, 3), (0x2d6, 2), (0x2d8, 2), (0x2da, 5), (0x2df, 5), (0x2e4, 5), (0x2e9, 5),
    (0x2ee, 4), (0x2f2, 3), (0x2f5, 6), (0x2fb, 6), (0x301, 3), (0x304, 4), (0x308, 4), (0x30c, 2),
    (0x30e, 2), (0x310, 2), (0x312, 4), (0x316, 3), (0x319, 2), (0x31b, 3), (0x31e, 2), (0x320, 3),
    (0x323, 3), (0x326, 2), (0x328, 3), (0x32b, 3), (0x32e, 3), (0x331, 3), (0x334, 3), (0x337, 4),
    (0x33b, 6), (0x341, 4), (0x345, 2), (0x347, 7), (0x34e, 1), (0x34f, 1), (0x350, 2), (0x352, 2),
    (0x354, 2), (0x356, 2), (0x358, 1), (0x359, 5), (0x35e, 2), (0x360, 3), (0x363, 3), (0x366, 2),
    (0x368, 3), (0x36b, 3), (0x36e, 3), (0x371, 3), (0x374, 4), (0x378, 6), (0x37e, 4), (0x382, 2),
    (0x384, 3), (0x387, 6), (0x38d, 2)]
  relocs := [⟨0xb7, .plt32, "sift", (-4)⟩, ⟨0x15b, .plt32, "trinkle", (-4)⟩,
    ⟨0x1a8, .plt32, "sift", (-4)⟩, ⟨0x221, .plt32, "trinkle", (-4)⟩,
    ⟨0x2a6, .plt32, "trinkle", (-4)⟩, ⟨0x2ea, .plt32, "trinkle", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x8 (.node 0xe (.node 0x33 (.node 0x78 (.node 0xfb
    (.node 0x1f8 .nil .nil) (.node 0x2e9 .nil .nil)) (.node 0x175 (.node 0x271 .nil .nil)
    (.node 0x352 .nil .nil))) (.node 0xbb (.node 0x135 (.node 0x236 .nil .nil)
    (.node 0x320 .nil .nil)) (.node 0x1b4 (.node 0x2ad .nil .nil) (.node 0x382 .nil .nil))))
    (.node 0x59 (.node 0x99 (.node 0x115 (.node 0x216 .nil .nil) (.node 0x30c .nil .nil))
    (.node 0x194 (.node 0x28f .nil .nil) (.node 0x366 .nil .nil))) (.node 0xdf (.node 0x155
    (.node 0x255 .nil .nil) (.node 0x337 .nil .nil)) (.node 0x1d6 (.node 0x2cb .nil .nil) .nil))))
    (.node 0x22 (.node 0x42 (.node 0x87 (.node 0x10a (.node 0x205 .nil .nil)
    (.node 0x2fb .nil .nil)) (.node 0x185 (.node 0x27f .nil .nil) (.node 0x359 .nil .nil)))
    (.node 0xce (.node 0x141 (.node 0x246 .nil .nil) (.node 0x32b .nil .nil)) (.node 0x1c5
    (.node 0x2bd .nil .nil) .nil))) (.node 0x6b (.node 0xa9 (.node 0x122 (.node 0x226 .nil .nil)
    (.node 0x316 .nil .nil)) (.node 0x1a2 (.node 0x29b .nil .nil) (.node 0x371 .nil .nil)))
    (.node 0xee (.node 0x161 (.node 0x263 .nil .nil) (.node 0x347 .nil .nil)) (.node 0x1e5
    (.node 0x2d8 .nil .nil) .nil))))) (.node 0xc (.node 0x1a (.node 0x3a (.node 0x7f (.node 0x101
    (.node 0x1fe .nil .nil) (.node 0x2f2 .nil .nil)) (.node 0x17d (.node 0x277 .nil .nil)
    (.node 0x356 .nil .nil))) (.node 0xc5 (.node 0x13d (.node 0x23c .nil .nil)
    (.node 0x326 .nil .nil)) (.node 0x1be (.node 0x2b5 .nil .nil) (.node 0x387 .nil .nil))))
    (.node 0x63 (.node 0xa3 (.node 0x11c (.node 0x220 .nil .nil) (.node 0x310 .nil .nil))
    (.node 0x19a (.node 0x294 .nil .nil) (.node 0x36b .nil .nil))) (.node 0xe8 (.node 0x15f
    (.node 0x25d .nil .nil) (.node 0x341 .nil .nil)) (.node 0x1df (.node 0x2d3 .nil .nil) .nil))))
    (.node 0x2d (.node 0x4b (.node 0x92 (.node 0x110 (.node 0x20c .nil .nil)
    (.node 0x304 .nil .nil)) (.node 0x18a (.node 0x287 .nil .nil) (.node 0x360 .nil .nil)))
    (.node 0xd9 (.node 0x14b (.node 0x24d .nil .nil) (.node 0x331 .nil .nil)) (.node 0x1cd
    (.node 0x2c5 .nil .nil) .nil))) (.node 0x71 (.node 0xb1 (.node 0x12d (.node 0x22c .nil .nil)
    (.node 0x31b .nil .nil)) (.node 0x1ac (.node 0x2a5 .nil .nil) (.node 0x378 .nil .nil)))
    (.node 0xf4 (.node 0x16b (.node 0x26a .nil .nil) (.node 0x34f .nil .nil)) (.node 0x1ed
    (.node 0x2df .nil .nil) .nil)))))) (.node 0x6 (.node 0xa (.node 0x15 (.node 0x36 (.node 0x7a
    (.node 0xfe (.node 0x1fb .nil .nil) (.node 0x2ee .nil .nil)) (.node 0x178
    (.node 0x274 .nil .nil) (.node 0x354 .nil .nil))) (.node 0xc0 (.node 0x138
    (.node 0x239 .nil .nil) (.node 0x323 .nil .nil)) (.node 0x1b9 (.node 0x2b0 .nil .nil)
    (.node 0x384 .nil .nil)))) (.node 0x60 (.node 0x9e (.node 0x119 (.node 0x21b .nil .nil)
    (.node 0x30e .nil .nil)) (.node 0x197 (.node 0x291 .nil .nil) (.node 0x368 .nil .nil)))
    (.node 0xe5 (.node 0x15a (.node 0x25a .nil .nil) (.node 0x33b .nil .nil)) (.node 0x1d9
    (.node 0x2ce .nil .nil) .nil)))) (.node 0x28 (.node 0x46 (.node 0x8d (.node 0x10d
    (.node 0x207 .nil .nil) (.node 0x301 .nil .nil)) (.node 0x188 (.node 0x284 .nil .nil)
    (.node 0x35e .nil .nil))) (.node 0xd4 (.node 0x146 (.node 0x249 .nil .nil)
    (.node 0x32e .nil .nil)) (.node 0x1c9 (.node 0x2c2 .nil .nil) .nil))) (.node 0x6e (.node 0xac
    (.node 0x127 (.node 0x227 .nil .nil) (.node 0x319 .nil .nil)) (.node 0x1a7
    (.node 0x2a0 .nil .nil) (.node 0x374 .nil .nil))) (.node 0xf1 (.node 0x166
    (.node 0x266 .nil .nil) (.node 0x34e .nil .nil)) (.node 0x1ea
    (.node 0x2da .nil .nil) .nil))))) (.node 0xd (.node 0x1f (.node 0x3f (.node 0x82 (.node 0x104
    (.node 0x203 .nil .nil) (.node 0x2f5 .nil .nil)) (.node 0x180 (.node 0x27c .nil .nil)
    (.node 0x358 .nil .nil))) (.node 0xca (.node 0x13f (.node 0x240 .nil .nil)
    (.node 0x328 .nil .nil)) (.node 0x1c2 (.node 0x2b9 .nil .nil) (.node 0x38d .nil .nil))))
    (.node 0x67 (.node 0xa6 (.node 0x11f (.node 0x225 .nil .nil) (.node 0x312 .nil .nil))
    (.node 0x19d (.node 0x296 .nil .nil) (.node 0x36e .nil .nil))) (.node 0xeb (.node 0x160
    (.node 0x260 .nil .nil) (.node 0x345 .nil .nil)) (.node 0x1e2 (.node 0x2d6 .nil .nil) .nil))))
    (.node 0x30 (.node 0x4e (.node 0x97 (.node 0x113 (.node 0x211 .nil .nil)
    (.node 0x308 .nil .nil)) (.node 0x18f (.node 0x28c .nil .nil) (.node 0x363 .nil .nil)))
    (.node 0xdc (.node 0x150 (.node 0x251 .nil .nil) (.node 0x334 .nil .nil)) (.node 0x1d2
    (.node 0x2c8 .nil .nil) .nil))) (.node 0x75 (.node 0xb6 (.node 0x132 (.node 0x231 .nil .nil)
    (.node 0x31e .nil .nil)) (.node 0x1af (.node 0x2aa .nil .nil) (.node 0x37e .nil .nil)))
    (.node 0xf7 (.node 0x16f (.node 0x26e .nil .nil) (.node 0x350 .nil .nil)) (.node 0x1f3
    (.node 0x2e4 .nil .nil) .nil)))))))
  firsts := (.node 0x0 (.node 0xc (.node 0x20 (.node 0x34 (.node 0x5f (.node 0xcf .nil .nil) .nil)
    (.node 0x93 (.node 0xf0 .nil .nil) .nil)) (.node 0x47 (.node 0x7e (.node 0xe3 .nil .nil) .nil)
    (.node 0xc0 .nil .nil))) (.node 0x2f (.node 0x41 (.node 0x6d (.node 0xd9 .nil .nil) .nil)
    (.node 0xae .nil .nil)) (.node 0x59 (.node 0x8f (.node 0xec .nil .nil) .nil)
    (.node 0xc5 .nil .nil)))) (.node 0x18 (.node 0x27 (.node 0x40 (.node 0x65
    (.node 0xd2 .nil .nil) .nil) (.node 0xa1 (.node 0xf2 .nil .nil) .nil)) (.node 0x4d (.node 0x8a
    (.node 0xeb .nil .nil) .nil) (.node 0xc3 .nil .nil))) (.node 0x32 (.node 0x43 (.node 0x76
    (.node 0xdb .nil .nil) .nil) (.node 0xb7 .nil .nil)) (.node 0x5d (.node 0x91
    (.node 0xee .nil .nil) .nil) (.node 0xca .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1]
    (.node [2, 2, 2, 2, 1, 2, 0] (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    (.node [2, 2, 2, 2, 2, 1] (.node [2, 3, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 1] .nil .nil) .nil))
    (.node [2, 2, 2, 2, 2, 1] (.node [1, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1, 3]
    (.node [2, 2, 2, 2, 2, 2, 2, 2] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil)))
    (.node [2, 2, 0] (.node [2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 0]
    (.node [2, 1] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 1, 2, 2, 2] .nil .nil))
    (.node [2, 2, 2, 2] (.node [2, 2] (.node [2, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 1] .nil .nil)))) (.node [2, 2, 2, 2, 2, 1, 2, 1]
    (.node [2, 2, 2, 2, 2, 1, 1, 3] (.node [2] (.node [2, 2, 2, 2, 2, 1, 1, 3]
    (.node [2, 2, 2, 2, 2, 2, 1] .nil .nil) .nil) (.node [2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 3]
    (.node [0] .nil .nil) .nil)) (.node [1, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1, 3]
    (.node [3, 3, 2, 2, 0] (.node [2] .nil .nil) .nil) (.node [2, 2] .nil .nil))) (.node [4, 1]
    (.node [2, 2, 2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 1]
    (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil)
    (.node [2, 1, 2, 2, 2, 2, 2, 2, 3] .nil .nil)) (.node [2, 1] (.node [4, 1]
    (.node [2, 1] .nil .nil) .nil) (.node [2, 2, 2, 2, 1] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ff4018d4 (.node 0x6dff81ffc058b0 (.node 0x6dff81ffc0f8b8
    (.node 0x6dff81ffc0f8b9 (.node 0x6dff81ffc0efdd .nil .nil) .nil) (.node 0x6dff81ffc0ec98
    (.node 0x6dff81ffc0efdf .nil .nil) .nil)) (.node 0x6dff81ffc0ecb9 (.node 0x6dff81ffc0fcb9
    (.node 0x6dff81ffc0efdd .nil .nil) .nil) (.node 0x6dff81ffc0fb3b .nil .nil)))
    (.node 0x6dff81ffc0f839 (.node 0x6dff81ffc0fcb9 (.node 0x6dff81ffc0f839
    (.node 0x6dff81ffc0efdf .nil .nil) .nil) (.node 0x6dff81ffc0fc38 .nil .nil))
    (.node 0x6dff81ffc0f839 (.node 0x6dff81ffc0fb3b (.node 0x6dff81ffc0efdf .nil .nil) .nil)
    (.node 0x6dff81ffc0ef9b .nil .nil)))) (.node 0x6dff81ffc059f5 (.node 0x6dff81ffc0fcb9
    (.node 0x6dff81ffc0fcb9 (.node 0x6dff81ffc0fcb9 (.node 0x6dff81ffc0efd5 .nil .nil) .nil)
    (.node 0x6dff81ffc0fefc (.node 0x6dff81ffc00fd7 .nil .nil) .nil)) (.node 0x6dff81ffc0fcb9
    (.node 0x6dff81ffc0eb5a (.node 0x6dff81ffc0efdf .nil .nil) .nil)
    (.node 0x6dff81ffc0fb1b .nil .nil))) (.node 0x6dff81ffc0fcb9 (.node 0x6dff81ffc0fcb9
    (.node 0x6dff81ffc0dcb9 (.node 0x6dff81ffc00fd7 .nil .nil) .nil)
    (.node 0x6dff81ffc0deb9 .nil .nil)) (.node 0x6dff81ffc0fcb9 (.node 0x6dff81ffc0ef9b
    (.node 0x6dff81ffc0efdf .nil .nil) .nil) (.node 0x6dff81ffc0ef9f .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b40 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 34, RegMap.args (entryMap (live 40)) 55⟩)

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 240) (testR64R64Effect (π.pc code 240) 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 56) (.exec (π.pc code 240) (fun s => s.RIP = (π.pc code 240)) (testR64R64Effect (π.pc code 240) 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 238) (cmpR64Imm8Effect (π.pc code 238) 3 0x1) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 238) (fun s => s.RIP = (π.pc code 238)) (cmpR64Imm8Effect (π.pc code 238) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 236) (cmpR32Imm8Effect (π.pc code 236) 4 10 0x1) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 236) (fun s => s.RIP = (π.pc code 236)) (cmpR32Imm8Effect (π.pc code 236) 4 10 0x1) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 235) (subR64R64Effect (π.pc code 235) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 14] []) (.reg (.gpr 7))) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 235) (fun s => s.RIP = (π.pc code 235)) (subR64R64Effect (π.pc code 235) 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.terminate (.br ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 227) (movR32Imm32Effect (π.pc code 227) 5 1 0x40) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 227) (fun s => s.RIP = (π.pc code 227)) (movR32Imm32Effect (π.pc code 227) 5 1 0x40) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 228) (subR32R32Effect (π.pc code 228) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 2] []) (.reg (.gpr 1))) #v[55, 2]
    (.letOp (n := 58) (.exec (π.pc code 228) (fun s => s.RIP = (π.pc code 228)) (subR32R32Effect (π.pc code 228) 2 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 59) (.out (π.pc code 229) (movR64R64Effect (π.pc code 229) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 229) (fun s => s.RIP = (π.pc code 229)) (movR64R64Effect (π.pc code 229) 2 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 230) (shlR64ClEffect (π.pc code 230) 3 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 230) (fun s => s.RIP = (π.pc code 230)) (shlR64ClEffect (π.pc code 230) 3 2) (Reg.operands [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 231) (movR32R32Effect (π.pc code 231) 2 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 231) (fun s => s.RIP = (π.pc code 231)) (movR32R32Effect (π.pc code 231) 2 1 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 232) (shrR64ClEffect (π.pc code 232) 3 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[3, 63]
    (.letOp (n := 66) (.exec (π.pc code 232) (fun s => s.RIP = (π.pc code 232)) (shrR64ClEffect (π.pc code 232) 3 3) (Reg.operands [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[3, 63]
    (.letOp (n := 67) (.out (π.pc code 233) (shrR64ClEffect (π.pc code 233) 3 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 13))) #v[13, 63]
    (.letOp (n := 68) (.exec (π.pc code 233) (fun s => s.RIP = (π.pc code 233)) (shrR64ClEffect (π.pc code 233) 3 13) (Reg.operands [.gpr 13, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[13, 63]
    (.letOp (n := 69) (.out (π.pc code 234) (orR64R64Effect (π.pc code 234) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 2] []) (.reg (.gpr 3))) #v[65, 61]
    (.letOp (n := 70) (.exec (π.pc code 234) (fun s => s.RIP = (π.pc code 234)) (orR64R64Effect (π.pc code 234) 3 2) (Reg.operands [.gpr 3, .gpr 2] [])) #v[65, 61]
    (.terminate (.br ⟨.local 36, RegMap.args [(0, 0), (1, 63), (2, 61), (3, 69), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 67), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 219) (addR64Imm32Effect (π.pc code 219) 4 0x348) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 219) (fun s => s.RIP = (π.pc code 219)) (addR64Imm32Effect (π.pc code 219) 4 0x348) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 220) (popR64Effect (π.pc code 220) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 220) (popR64Effect (π.pc code 220) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 220) (ForAllInputs (DataPopPre (π.pc code 220))) (popR64Effect (π.pc code 220) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 221) (popR64Effect (π.pc code 221) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 221) (popR64Effect (π.pc code 221) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 221) (ForAllInputs (DataPopPre (π.pc code 221))) (popR64Effect (π.pc code 221) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 222) (popR64Effect (π.pc code 222) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 222) (popR64Effect (π.pc code 222) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 222) (ForAllInputs (DataPopPre (π.pc code 222))) (popR64Effect (π.pc code 222) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 223) (popR64Effect (π.pc code 223) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 223) (popR64Effect (π.pc code 223) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 223) (ForAllInputs (DataPopPre (π.pc code 223))) (popR64Effect (π.pc code 223) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 224) (popR64Effect (π.pc code 224) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 224) (popR64Effect (π.pc code 224) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 224) (ForAllInputs (DataPopPre (π.pc code 224))) (popR64Effect (π.pc code 224) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 225) (popR64Effect (π.pc code 225) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 225) (popR64Effect (π.pc code 225) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 225) (ForAllInputs (DataPopPre (π.pc code 225))) (popR64Effect (π.pc code 225) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 226) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 226) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 226) (ForAllInputs (DataRetPre (π.pc code 226))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 217) (cmpR64Imm8Effect (π.pc code 217) 3 0x1) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (cmpR64Imm8Effect (π.pc code 217) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 210) (movR64R64Effect (π.pc code 210) 3 13) (EffectPart.reads (.reg (.gpr 3)) [.gpr 13] []) (.reg (.gpr 3))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (movR64R64Effect (π.pc code 210) 3 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 211) (leaR32Effect (π.pc code 211) 3 1 (.base 2 (.d8 0xc0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 211) (fun s => s.RIP = (π.pc code 211)) (leaR32Effect (π.pc code 211) 3 1 (.base 2 (.d8 0xc0))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 212) (subR64R64Effect (π.pc code 212) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 14] []) (.reg (.gpr 7))) #v[7, 14]
    (.letOp (n := 60) (.exec (π.pc code 212) (fun s => s.RIP = (π.pc code 212)) (subR64R64Effect (π.pc code 212) 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.letOp (n := 61) (.out (π.pc code 213) (xorR32R32Effect (π.pc code 213) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 213) (fun s => s.RIP = (π.pc code 213)) (xorR32R32Effect (π.pc code 213) 3 13 13) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 214) (shrR64ClEffect (π.pc code 214) 3 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[55, 57]
    (.letOp (n := 64) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (shrR64ClEffect (π.pc code 214) 3 3) (Reg.operands [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 57]
    (.letOp (n := 65) (.out (π.pc code 215) (cmpR32Imm8Effect (π.pc code 215) 4 10 0x1) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 66) (.exec (π.pc code 215) (fun s => s.RIP = (π.pc code 215)) (cmpR32Imm8Effect (π.pc code 215) 4 10 0x1) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 22, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 63), (4, 4), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (13, 61), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 33, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 63), (4, 4), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (13, 61), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 207) (addR32R32Effect (π.pc code 207) 3 10 6) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 6] []) (.reg (.gpr 10))) #v[10, 6]
    (.letOp (n := 56) (.exec (π.pc code 207) (fun s => s.RIP = (π.pc code 207)) (addR32R32Effect (π.pc code 207) 3 10 6) (Reg.operands [.gpr 10, .gpr 6] [])) #v[10, 6]
    (.letOp (n := 57) (.out (π.pc code 208) (cmpR32Imm8Effect (π.pc code 208) 3 2 0x3f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 58) (.out (π.pc code 208) (cmpR32Imm8Effect (π.pc code 208) 3 2 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (cmpR32Imm8Effect (π.pc code 208) 3 2 0x3f) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 35, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 32, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 202) (bsfR64R64Effect (π.pc code 202) 4 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 13] []) (.reg (.gpr 2))) #v[2, 13]
    (.letOp (n := 56) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (bsfR64R64Effect (π.pc code 202) 4 2 13) (Reg.operands [.gpr 2, .gpr 13] [])) #v[2, 13]
    (.letOp (n := 57) (.out (π.pc code 203) (addR32Imm8Effect (π.pc code 203) 3 2 0x40) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (addR32Imm8Effect (π.pc code 203) 3 2 0x40) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 204) (movR32R32Effect (π.pc code 204) 2 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 204) (fun s => s.RIP = (π.pc code 204)) (movR32R32Effect (π.pc code 204) 2 6 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 205) (cmpR32Imm8Effect (π.pc code 205) 3 2 0x40) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (cmpR32Imm8Effect (π.pc code 205) 3 2 0x40) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 36, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 197) (leaR64Effect (π.pc code 197) 2 (.base 3 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (leaR64Effect (π.pc code 197) 2 (.base 3 (.d8 0xff))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 198) (bsfR64R64Effect (π.pc code 198) 4 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 2] []) (.reg (.gpr 2))) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 198) (fun s => s.RIP = (π.pc code 198)) (bsfR64R64Effect (π.pc code 198) 4 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 59) (.out (π.pc code 199) (movR32R32Effect (π.pc code 199) 2 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (movR32R32Effect (π.pc code 199) 2 6 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 200) (testR32R32Effect (π.pc code 200) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (testR32R32Effect (π.pc code 200) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[57, 57]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 195) (movR32Imm32Effect (π.pc code 195) 6 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (movR32Imm32Effect (π.pc code 195) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 196) (movR64R64Effect (π.pc code 196) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (movR64R64Effect (π.pc code 196) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (7, 57), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 192) (addR64Imm8Effect (π.pc code 192) 4 0x20) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 192) (fun s => s.RIP = (π.pc code 192)) (addR64Imm8Effect (π.pc code 192) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 193) (cmpR32Imm8Effect (π.pc code 193) 3 5 0x1) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (cmpR32Imm8Effect (π.pc code 193) 3 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 55), (5, 5), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 28, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 55), (5, 5), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 183) (movR64R64Effect (π.pc code 183) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (movR64R64Effect (π.pc code 183) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.exec (π.pc code 184) (ForAllInputs (DataStorePre (π.pc code 184) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 184) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 184) 0 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 58) (.out (π.pc code 185) (movR64R64Effect (π.pc code 185) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 185) (fun s => s.RIP = (π.pc code 185)) (movR64R64Effect (π.pc code 185) 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.out (π.pc code 186) (pushR64Effect (π.pc code 186) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 61) (.exec (π.pc code 186) (ForAllInputs (DataPushPre (π.pc code 186))) (pushR64Effect (π.pc code 186) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 62) (.out (π.pc code 187) (pushImm8Effect (π.pc code 187) 2 0x1) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 187) (ForAllInputs (DataPushPre (π.pc code 187))) (pushImm8Effect (π.pc code 187) 2 0x1) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 64) (.out (π.pc code 188) (movR64M64Effect (π.pc code 188) 8 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 188) (ForAllInputs (DataLoadPre (π.pc code 188) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 188) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 188) 8 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 66) (.out (π.pc code 189) (movR64M64Effect (π.pc code 189) 1 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[62]
    (.letOp (n := 67) (.exec (π.pc code 189) (ForAllInputs (DataLoadPre (π.pc code 189) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 189) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 189) 1 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 68) (.out (π.pc code 190) (movR64M64Effect (π.pc code 190) 2 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[62]
    (.letOp (n := 69) (.exec (π.pc code 190) (ForAllInputs (DataLoadPre (π.pc code 190) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 190) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 190) 2 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 70) (.out (π.pc code 191) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 192)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 71) (.exec (π.pc code 191) (ForAllInputs (DataPushPre (π.pc code 191))) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 192)) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 72) (.const ⟨64, π.pc code 192⟩) #v[]
    (.terminate (.call ⟨.fn "trinkle", RegMap.args [(0, 0), (1, 66), (2, 68), (3, 3), (4, 70), (5, 5), (6, 55), (7, 7), (8, 64), (9, 9), (10, 10), (11, 11), (12, 12), (13, 58), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 27, kept := #v[], arity := rfl, guard := some (Fin.last 72) })))))))))))))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 174) (movR64R64Effect (π.pc code 174) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (movR64R64Effect (π.pc code 174) 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 175) (movR64R64Effect (π.pc code 175) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (movR64R64Effect (π.pc code 175) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 176) (leaR64Effect (π.pc code 176) 3 (.sib 3 (some 3) 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 3] []) (.reg (.gpr 3))) #v[3, 3]
    (.letOp (n := 60) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (leaR64Effect (π.pc code 176) 3 (.sib 3 (some 3) 0 (.d8 0x1))) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 61) (.out (π.pc code 177) (shrR64Effect (π.pc code 177) 4 6 63) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (shrR64Effect (π.pc code 177) 4 6 63) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 178) (andR64Imm8Effect (π.pc code 178) 0 0xfe) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (andR64Imm8Effect (π.pc code 178) 0 0xfe) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 65) (.exec (π.pc code 179) (ForAllInputs (DataStorePre (π.pc code 179) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 179) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 179) 3 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 66) (.out (π.pc code 180) (movR32R32Effect (π.pc code 180) 3 9 5) (EffectPart.reads (.reg (.gpr 9)) [.gpr 5] []) (.reg (.gpr 9))) #v[5]
    (.letOp (n := 67) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (movR32R32Effect (π.pc code 180) 3 9 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 68) (.out (π.pc code 181) (orR64R64Effect (π.pc code 181) 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6] []) (.reg (.gpr 0))) #v[63, 61]
    (.letOp (n := 69) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (orR64R64Effect (π.pc code 181) 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[63, 61]
    (.letOp (n := 70) (.out (π.pc code 182) (movR64R64Effect (π.pc code 182) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 71) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (movR64R64Effect (π.pc code 182) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 26, RegMap.args [(0, 68), (3, 59), (4, 4), (5, 5), (6, 61), (7, 70), (9, 66), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 161) (movR64M64Effect (π.pc code 161) 0 (.sib 4 (some 2) 3 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4, .gpr 2] []) (.reg (.gpr 0))) #v[4, 2]
    (.letOp (n := 56) (.exec (π.pc code 161) (ForAllInputs (DataLoadPre (π.pc code 161) (fun s => AddrMode.addr (.sib 4 (some 2) 3 (.d8 0x40)) s ((π.pc code 161) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 161) 0 (.sib 4 (some 2) 3 (.d8 0x40))) (Reg.operands [.gpr 4, .gpr 2] [])) #v[4, 2]
    (.letOp (n := 57) (.out (π.pc code 162) (movR64R64Effect (π.pc code 162) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 162) (fun s => s.RIP = (π.pc code 162)) (movR64R64Effect (π.pc code 162) 2 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 59) (.exec (π.pc code 163) (ForAllInputs (DataStorePre (π.pc code 163) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 163) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 163) 3 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[3, 4]
    (.letOp (n := 60) (.out (π.pc code 164) (shrR64Effect (π.pc code 164) 3 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (shrR64Effect (π.pc code 164) 3 2 1) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 165) (ForAllInputs (DataStorePre (π.pc code 165) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 165) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 165) 2 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[60, 4]
    (.letOp (n := 63) (.out (π.pc code 166) (addR64R64Effect (π.pc code 166) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 14] []) (.reg (.gpr 0))) #v[55, 14]
    (.letOp (n := 64) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (addR64R64Effect (π.pc code 166) 0 14) (Reg.operands [.gpr 0, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 65) (.out (π.pc code 167) (pushR64Effect (π.pc code 167) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 66) (.exec (π.pc code 167) (ForAllInputs (DataPushPre (π.pc code 167))) (pushR64Effect (π.pc code 167) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 67) (.out (π.pc code 168) (subR64R64Effect (π.pc code 168) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0] []) (.reg (.gpr 7))) #v[7, 63]
    (.letOp (n := 68) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (subR64R64Effect (π.pc code 168) 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 63]
    (.letOp (n := 69) (.out (π.pc code 169) (pushImm8Effect (π.pc code 169) 2 0x1) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 169) (ForAllInputs (DataPushPre (π.pc code 169))) (pushImm8Effect (π.pc code 169) 2 0x1) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 71) (.out (π.pc code 170) (movR64M64Effect (π.pc code 170) 8 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 170) (ForAllInputs (DataLoadPre (π.pc code 170) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 170) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 170) 8 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 171) (movR64M64Effect (π.pc code 171) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[69]
    (.letOp (n := 74) (.exec (π.pc code 171) (ForAllInputs (DataLoadPre (π.pc code 171) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 171) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 171) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 75) (.out (π.pc code 172) (movR64M64Effect (π.pc code 172) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[69]
    (.letOp (n := 76) (.exec (π.pc code 172) (ForAllInputs (DataLoadPre (π.pc code 172) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 172) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 172) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 77) (.out (π.pc code 173) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 174)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 78) (.exec (π.pc code 173) (ForAllInputs (DataPushPre (π.pc code 173))) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 174)) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 79) (.const ⟨64, π.pc code 174⟩) #v[]
    (.terminate (.call ⟨.fn "trinkle", RegMap.args [(0, 63), (1, 73), (2, 75), (3, 3), (4, 77), (5, 5), (6, 6), (7, 67), (8, 71), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩ { target := .local 25, kept := #v[], arity := rfl, guard := some (Fin.last 79) }))))))))))))))))))))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 147) (movR64R64Effect (π.pc code 147) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (movR64R64Effect (π.pc code 147) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 148) (shlR64Effect (π.pc code 148) 4 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (shlR64Effect (π.pc code 148) 4 3 2) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 149) (leaR32Effect (π.pc code 149) 4 5 (.base 10 (.d8 0xfe))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 10] []) (.reg (.gpr 5))) #v[10]
    (.letOp (n := 60) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (leaR32Effect (π.pc code 149) 4 5 (.base 10 (.d8 0xfe))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 61) (.out (π.pc code 150) (leaR32Effect (π.pc code 150) 4 9 (.base 10 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10] []) (.reg (.gpr 9))) #v[10]
    (.letOp (n := 62) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (leaR32Effect (π.pc code 150) 4 9 (.base 10 (.d8 0xff))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 63) (.out (π.pc code 151) (shrdR64R64Effect (π.pc code 151) 5 2 13 62) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55, 13]
    (.letOp (n := 64) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (shrdR64R64Effect (π.pc code 151) 5 2 13 62) (Reg.operands [.gpr 2, .gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 13]
    (.letOp (n := 65) (.out (π.pc code 152) (shrR64Effect (π.pc code 152) 3 3 1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 66) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (shrR64Effect (π.pc code 152) 3 3 1) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 67) (.out (π.pc code 153) (movR64R64Effect (π.pc code 153) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (movR64R64Effect (π.pc code 153) 12 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.out (π.pc code 154) (movR64R64Effect (π.pc code 154) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 70) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (movR64R64Effect (π.pc code 154) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 71) (.out (π.pc code 155) (movR64R64Effect (π.pc code 155) 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[63]
    (.letOp (n := 72) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (movR64R64Effect (π.pc code 155) 13 2) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 73) (.out (π.pc code 156) (xorR64Imm8Effect (π.pc code 156) 3 0x3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[65]
    (.letOp (n := 74) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (xorR64Imm8Effect (π.pc code 156) 3 0x3) (Reg.operands [.gpr 3] [])) #v[65]
    (.letOp (n := 75) (.out (π.pc code 157) (shlR64Effect (π.pc code 157) 4 2 63) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 76) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (shlR64Effect (π.pc code 157) 4 2 63) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.letOp (n := 77) (.out (π.pc code 158) (subR64R64Effect (π.pc code 158) 12 14) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 14] []) (.reg (.gpr 12))) #v[67, 14]
    (.letOp (n := 78) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (subR64R64Effect (π.pc code 158) 12 14) (Reg.operands [.gpr 12, .gpr 14] [])) #v[67, 14]
    (.letOp (n := 79) (.out (π.pc code 159) (orR64R64Effect (π.pc code 159) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 2] []) (.reg (.gpr 3))) #v[73, 75]
    (.letOp (n := 80) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (orR64R64Effect (π.pc code 159) 3 2) (Reg.operands [.gpr 3, .gpr 2] [])) #v[73, 75]
    (.letOp (n := 81) (.out (π.pc code 160) (movsxdR64R32Effect (π.pc code 160) 3 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 82) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (movsxdR64R32Effect (π.pc code 160) 3 2 5) (Reg.operands [.gpr 5] [])) #v[59]
    (.terminate (.br ⟨.local 24, RegMap.args [(2, 81), (3, 79), (4, 4), (5, 59), (6, 69), (7, 7), (9, 61), (10, 10), (11, 11), (12, 77), (13, 71), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 83⟩)))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 145) (cmpR32Imm8Effect (π.pc code 145) 4 10 0x1) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.out (π.pc code 145) (cmpR32Imm8Effect (π.pc code 145) 4 10 0x1) (EffectPart.reads (.flag .SF) [.gpr 10] []) (.flag .SF)) #v[10]
    (.letOp (n := 57) (.out (π.pc code 145) (cmpR32Imm8Effect (π.pc code 145) 4 10 0x1) (EffectPart.reads (.flag .OF) [.gpr 10] []) (.flag .OF)) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (cmpR32Imm8Effect (π.pc code 145) 4 10 0x1) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 143) (movR32R32Effect (π.pc code 143) 3 10 5) (EffectPart.reads (.reg (.gpr 10)) [.gpr 5] []) (.reg (.gpr 10))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (movR32R32Effect (π.pc code 143) 3 10 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 144) (movR64R64Effect (π.pc code 144) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (movR64R64Effect (π.pc code 144) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (7, 57), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 138) (popR64Effect (π.pc code 138) 1 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 138) (popR64Effect (π.pc code 138) 1 0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 138) (ForAllInputs (DataPopPre (π.pc code 138))) (popR64Effect (π.pc code 138) 1 0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 139) (popR64Effect (π.pc code 139) 1 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 139) (popR64Effect (π.pc code 139) 1 2) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 139) (ForAllInputs (DataPopPre (π.pc code 139))) (popR64Effect (π.pc code 139) 1 2) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 140) (movR64M64Effect (π.pc code 140) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 140) (ForAllInputs (DataLoadPre (π.pc code 140) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 140) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 140) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 141) (movR32M32Effect (π.pc code 141) 10 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 141) (ForAllInputs (DataLoadPre (π.pc code 141) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 141) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 141) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[59]
    (.terminate (.br ⟨.local 37, RegMap.args [(0, 55), (1, 1), (2, 58), (3, 3), (4, 59), (6, 6), (7, 61), (8, 8), (9, 9), (10, 63), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 126) (ForAllInputs (DataStorePre (π.pc code 126) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 126) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 126) 3 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[3, 4]
    (.letOp (n := 56) (.out (π.pc code 127) (movR32R32Effect (π.pc code 127) 3 9 10) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10] []) (.reg (.gpr 9))) #v[10]
    (.letOp (n := 57) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (movR32R32Effect (π.pc code 127) 3 9 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 58) (.out (π.pc code 128) (movR64R64Effect (π.pc code 128) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 59) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (movR64R64Effect (π.pc code 128) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 129) (ForAllInputs (DataStorePre (π.pc code 129) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 129) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 129) 13 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 13, .gpr 4] [])) #v[13, 4]
    (.letOp (n := 61) (.out (π.pc code 130) (pushR64Effect (π.pc code 130) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 62) (.exec (π.pc code 130) (ForAllInputs (DataPushPre (π.pc code 130))) (pushR64Effect (π.pc code 130) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 63) (.out (π.pc code 131) (pushImm8Effect (π.pc code 131) 2 0x0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 131) (ForAllInputs (DataPushPre (π.pc code 131))) (pushImm8Effect (π.pc code 131) 2 0x0) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 132) (movR64M64Effect (π.pc code 132) 8 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 132) (ForAllInputs (DataLoadPre (π.pc code 132) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 132) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 132) 8 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 133) (movR64M64Effect (π.pc code 133) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 133) (ForAllInputs (DataLoadPre (π.pc code 133) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 133) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 133) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 134) (movR64M64Effect (π.pc code 134) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 70) (.exec (π.pc code 134) (ForAllInputs (DataLoadPre (π.pc code 134) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 134) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 134) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 71) (.exec (π.pc code 135) (ForAllInputs (DataStorePre (π.pc code 135) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3c)) s ((π.pc code 135) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 135) 10 (.sib 4 none 0 (.d8 0x3c))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 63]
    (.letOp (n := 72) (.exec (π.pc code 136) (ForAllInputs (DataStorePre (π.pc code 136) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 136) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 136) 7 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 63]
    (.letOp (n := 73) (.out (π.pc code 137) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 138)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 74) (.exec (π.pc code 137) (ForAllInputs (DataPushPre (π.pc code 137))) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 138)) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 75) (.const ⟨64, π.pc code 138⟩) #v[]
    (.terminate (.call ⟨.fn "trinkle", RegMap.args [(0, 0), (1, 67), (2, 69), (3, 3), (4, 73), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 20, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))))))))))))))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 118) (leaR32Effect (π.pc code 118) 4 1 (.base 10 (.d8 0xbf))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 10] []) (.reg (.gpr 1))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (leaR32Effect (π.pc code 118) 4 1 (.base 10 (.d8 0xbf))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 119) (addR64R64Effect (π.pc code 119) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 14] []) (.reg (.gpr 7))) #v[7, 14]
    (.letOp (n := 58) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (addR64R64Effect (π.pc code 119) 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.letOp (n := 59) (.out (π.pc code 120) (movR32Imm32Effect (π.pc code 120) 6 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (movR32Imm32Effect (π.pc code 120) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 121) (shlR64ClEffect (π.pc code 121) 3 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[3, 55]
    (.letOp (n := 62) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (shlR64ClEffect (π.pc code 121) 3 3) (Reg.operands [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[3, 55]
    (.letOp (n := 63) (.out (π.pc code 122) (movR64R64Effect (π.pc code 122) 13 3) (EffectPart.reads (.reg (.gpr 13)) [.gpr 3] []) (.reg (.gpr 13))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (movR64R64Effect (π.pc code 122) 13 3) (Reg.operands [.gpr 3] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 123) (movR32Imm32Effect (π.pc code 123) 5 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (movR32Imm32Effect (π.pc code 123) 5 3 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 124) (cmpR64R64Effect (π.pc code 124) 7 5) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 5] []) (.flag .CF)) #v[57, 5]
    (.letOp (n := 68) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (cmpR64R64Effect (π.pc code 124) 7 5) (Reg.operands [.gpr 7, .gpr 5] [])) #v[57, 5]
    (.letOp (n := 69) (.pure (condOp 2)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 11, RegMap.args [(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 55), (3, 65), (4, 4), (5, 5), (7, 57), (10, 59), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 109) (movR64R64Effect (π.pc code 109) 2 13) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (movR64R64Effect (π.pc code 109) 2 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 110) (movR32M32Effect (π.pc code 110) 10 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 110) (ForAllInputs (DataLoadPre (π.pc code 110) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 110) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 110) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 111) (movR64M64Effect (π.pc code 111) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 111) (ForAllInputs (DataLoadPre (π.pc code 111) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 111) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 111) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 112) (shldR64R64Effect (π.pc code 112) 5 2 3 62) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55, 3]
    (.letOp (n := 62) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (shldR64R64Effect (π.pc code 112) 5 2 3 62) (Reg.operands [.gpr 2, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 3]
    (.letOp (n := 63) (.out (π.pc code 113) (shrR64Effect (π.pc code 113) 4 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 64) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (shrR64Effect (π.pc code 113) 4 13 2) (Reg.operands [.gpr 13, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[13]
    (.letOp (n := 65) (.out (π.pc code 114) (movR64R64Effect (π.pc code 114) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (movR64R64Effect (π.pc code 114) 3 2) (Reg.operands [.gpr 2] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 115) (addR32Imm8Effect (π.pc code 115) 4 10 0x2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[57]
    (.letOp (n := 68) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (addR32Imm8Effect (π.pc code 115) 4 10 0x2) (Reg.operands [.gpr 10] [])) #v[57]
    (.letOp (n := 69) (.out (π.pc code 116) (orR64Imm8Effect (π.pc code 116) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (orR64Imm8Effect (π.pc code 116) 3 0x1) (Reg.operands [.gpr 3] [])) #v[65]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (2, 61), (3, 69), (4, 4), (5, 5), (7, 59), (10, 67), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 101) (movR64M64Effect (π.pc code 101) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 101) (ForAllInputs (DataLoadPre (π.pc code 101) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 101) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 101) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 102) (movR64M64Effect (π.pc code 102) 1 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 102) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 102) 1 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 103) (movR32R32Effect (π.pc code 103) 3 8 10) (EffectPart.reads (.reg (.gpr 8)) [.gpr 10] []) (.reg (.gpr 8))) #v[10]
    (.letOp (n := 60) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movR32R32Effect (π.pc code 103) 3 8 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 61) (.out (π.pc code 104) (movR64R64Effect (π.pc code 104) 9 15) (EffectPart.reads (.reg (.gpr 9)) [.gpr 15] []) (.reg (.gpr 9))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (movR64R64Effect (π.pc code 104) 9 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 63) (.out (π.pc code 105) (movR64R64Effect (π.pc code 105) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 64) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (movR64R64Effect (π.pc code 105) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 65) (.exec (π.pc code 106) (ForAllInputs (DataStorePre (π.pc code 106) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 106) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 106) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 66) (.exec (π.pc code 107) (ForAllInputs (DataStorePre (π.pc code 107) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 107) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 107) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 67) (.out (π.pc code 108) (callEffect (fun _ => (π.sym "sift")) (π.pc code 109)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 108) (ForAllInputs (DataPushPre (π.pc code 108))) (callEffect (fun _ => (π.sym "sift")) (π.pc code 109)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 109⟩) #v[]
    (.terminate (.call ⟨.fn "sift", RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 67), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (addR64R64Effect (π.pc code 95) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 14] []) (.reg (.gpr 7))) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (addR64R64Effect (π.pc code 95) 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.letOp (n := 57) (.out (π.pc code 96) (shldR64R64Effect (π.pc code 96) 5 13 3 1) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 13))) #v[13, 3]
    (.letOp (n := 58) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (shldR64R64Effect (π.pc code 96) 5 13 3 1) (Reg.operands [.gpr 13, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[13, 3]
    (.letOp (n := 59) (.out (π.pc code 97) (xorR32R32Effect (π.pc code 97) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (xorR32R32Effect (π.pc code 97) 3 10 10) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 98) (leaR64Effect (π.pc code 98) 3 (.sib 3 (some 3) 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 3] []) (.reg (.gpr 3))) #v[3, 3]
    (.letOp (n := 62) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (leaR64Effect (π.pc code 98) 3 (.sib 3 (some 3) 0 (.d8 0x1))) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 63) (.out (π.pc code 99) (cmpR64R64Effect (π.pc code 99) 7 5) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 5] []) (.flag .CF)) #v[55, 5]
    (.letOp (n := 64) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (cmpR64R64Effect (π.pc code 99) 7 5) (Reg.operands [.gpr 7, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 65) (.pure (condOp 3)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 19, RegMap.args [(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 16, RegMap.args [(0, 0), (3, 61), (4, 4), (5, 5), (7, 55), (10, 59), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (cmpR32Imm8Effect (π.pc code 93) 4 10 0x1) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (cmpR32Imm8Effect (π.pc code 93) 4 10 0x1) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 6, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 15, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (popR64Effect (π.pc code 89) 1 1) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 89) (ForAllInputs (DataPopPre (π.pc code 89))) (popR64Effect (π.pc code 89) 1 1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 90) (popR64Effect (π.pc code 90) 1 6) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 90) (ForAllInputs (DataPopPre (π.pc code 90))) (popR64Effect (π.pc code 90) 1 6) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 91) (movR64M64Effect (π.pc code 91) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 91) (ForAllInputs (DataLoadPre (π.pc code 91) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 91) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 91) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 92) (movR32M32Effect (π.pc code 92) 10 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 92) (ForAllInputs (DataLoadPre (π.pc code 92) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 92) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 92) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[57]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 0), (3, 3), (4, 57), (5, 5), (7, 59), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 77) (ForAllInputs (DataStorePre (π.pc code 77) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 77) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 77) 3 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[3, 4]
    (.letOp (n := 56) (.out (π.pc code 78) (movR32R32Effect (π.pc code 78) 3 9 10) (EffectPart.reads (.reg (.gpr 9)) [.gpr 10] []) (.reg (.gpr 9))) #v[10]
    (.letOp (n := 57) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (movR32R32Effect (π.pc code 78) 3 9 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 58) (.out (π.pc code 79) (movR64R64Effect (π.pc code 79) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 59) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movR64R64Effect (π.pc code 79) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 80) (ForAllInputs (DataStorePre (π.pc code 80) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 80) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 80) 13 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 13, .gpr 4] [])) #v[13, 4]
    (.letOp (n := 61) (.out (π.pc code 81) (pushR64Effect (π.pc code 81) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 62) (.exec (π.pc code 81) (ForAllInputs (DataPushPre (π.pc code 81))) (pushR64Effect (π.pc code 81) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 63) (.out (π.pc code 82) (pushImm8Effect (π.pc code 82) 2 0x0) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 82) (ForAllInputs (DataPushPre (π.pc code 82))) (pushImm8Effect (π.pc code 82) 2 0x0) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 83) (movR64M64Effect (π.pc code 83) 8 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 83) (ForAllInputs (DataLoadPre (π.pc code 83) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 83) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 83) 8 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 84) (movR64M64Effect (π.pc code 84) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 84) (ForAllInputs (DataLoadPre (π.pc code 84) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 84) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 84) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 85) (movR64M64Effect (π.pc code 85) 2 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 70) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 85) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 85) 2 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 71) (.exec (π.pc code 86) (ForAllInputs (DataStorePre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3c)) s ((π.pc code 86) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 86) 10 (.sib 4 none 0 (.d8 0x3c))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 63]
    (.letOp (n := 72) (.exec (π.pc code 87) (ForAllInputs (DataStorePre (π.pc code 87) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 87) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 87) 7 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 63]
    (.letOp (n := 73) (.out (π.pc code 88) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 89)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 74) (.exec (π.pc code 88) (ForAllInputs (DataPushPre (π.pc code 88))) (callEffect (fun _ => (π.sym "trinkle")) (π.pc code 89)) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 75) (.const ⟨64, π.pc code 89⟩) #v[]
    (.terminate (.call ⟨.fn "trinkle", RegMap.args [(0, 0), (1, 67), (2, 69), (3, 3), (4, 73), (5, 5), (6, 58), (7, 7), (8, 65), (9, 56), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 75) }))))))))))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 71) (leaR32Effect (π.pc code 71) 4 12 (.base 10 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 10] []) (.reg (.gpr 12))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (leaR32Effect (π.pc code 71) 4 12 (.base 10 (.d8 0xff))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 72) (movR64R64Effect (π.pc code 72) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movR64R64Effect (π.pc code 72) 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 73) (movsxdR64R32Effect (π.pc code 73) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (movsxdR64R32Effect (π.pc code 73) 3 1 12) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 74) (subR64R64Effect (π.pc code 74) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7] []) (.reg (.gpr 2))) #v[57, 7]
    (.letOp (n := 62) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (subR64R64Effect (π.pc code 74) 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[57, 7]
    (.letOp (n := 63) (.out (π.pc code 75) (cmpMREffect (π.pc code 75) 5 64 2 (.sib 4 (some 1) 3 (.d8 0x40))) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 4, .gpr 1] []) (.flag .CF)) #v[61, 4, 59]
    (.letOp (n := 64) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 4 (some 1) 3 (.d8 0x40)) s ((π.pc code 75) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 75) 5 64 2 (.sib 4 (some 1) 3 (.d8 0x40))) (Reg.operands [.gpr 2, .gpr 4, .gpr 1] [])) #v[61, 4, 59]
    (.letOp (n := 65) (.pure (condOp 2)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 4, RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (movR64R64Effect (π.pc code 67) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (movR64R64Effect (π.pc code 67) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 68) (notR64Effect (π.pc code 68) 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (notR64Effect (π.pc code 68) 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 69) (andR32Imm8Effect (π.pc code 69) 3 2 0x3) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (andR32Imm8Effect (π.pc code 69) 3 2 0x3) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 16, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 11, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (cmpR64R64Effect (π.pc code 65) 7 5) (EffectPart.reads (.flag .CF) [.gpr 7, .gpr 5] []) (.flag .CF)) #v[7, 5]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (cmpR64R64Effect (π.pc code 65) 7 5) (Reg.operands [.gpr 7, .gpr 5] [])) #v[7, 5]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 19, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (addR64R64Effect (π.pc code 64) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 14] []) (.reg (.gpr 7))) #v[7, 14]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (addR64R64Effect (π.pc code 64) 7 14) (Reg.operands [.gpr 7, .gpr 14] [])) #v[7, 14]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (movR32Imm32Effect (π.pc code 52) 5 1 0x40) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR32Imm32Effect (π.pc code 52) 5 1 0x40) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 53) (movR64R64Effect (π.pc code 53) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR64R64Effect (π.pc code 53) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 54) (movR64R64Effect (π.pc code 54) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR64R64Effect (π.pc code 54) 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 55) (movR32Imm32Effect (π.pc code 55) 6 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR32Imm32Effect (π.pc code 55) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 56) (subR32R32Effect (π.pc code 56) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 12] []) (.reg (.gpr 1))) #v[55, 12]
    (.letOp (n := 64) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (subR32R32Effect (π.pc code 56) 3 1 12) (Reg.operands [.gpr 1, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 65) (.out (π.pc code 57) (shrR64ClEffect (π.pc code 57) 3 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57, 63]
    (.letOp (n := 66) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (shrR64ClEffect (π.pc code 57) 3 2) (Reg.operands [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57, 63]
    (.letOp (n := 67) (.out (π.pc code 58) (movR32R32Effect (π.pc code 58) 3 1 12) (EffectPart.reads (.reg (.gpr 1)) [.gpr 12] []) (.reg (.gpr 1))) #v[12]
    (.letOp (n := 68) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR32R32Effect (π.pc code 58) 3 1 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 69) (.out (π.pc code 59) (shlR64ClEffect (π.pc code 59) 3 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59, 67]
    (.letOp (n := 70) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (shlR64ClEffect (π.pc code 59) 3 0) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59, 67]
    (.letOp (n := 71) (.out (π.pc code 60) (shlR64ClEffect (π.pc code 60) 3 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[3, 67]
    (.letOp (n := 72) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (shlR64ClEffect (π.pc code 60) 3 3) (Reg.operands [.gpr 3, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[3, 67]
    (.letOp (n := 73) (.out (π.pc code 61) (orR64R64Effect (π.pc code 61) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[69, 65]
    (.letOp (n := 74) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (orR64R64Effect (π.pc code 61) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[69, 65]
    (.letOp (n := 75) (.out (π.pc code 62) (orR64Imm8Effect (π.pc code 62) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (orR64Imm8Effect (π.pc code 62) 3 0x1) (Reg.operands [.gpr 3] [])) #v[71]
    (.letOp (n := 77) (.out (π.pc code 63) (movR64R64Effect (π.pc code 63) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[73]
    (.letOp (n := 78) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (movR64R64Effect (π.pc code 63) 13 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 73), (1, 67), (2, 65), (3, 75), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 77), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (cmpR32Imm8Effect (π.pc code 50) 4 12 0x3f) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.out (π.pc code 50) (cmpR32Imm8Effect (π.pc code 50) 4 12 0x3f) (EffectPart.reads (.flag .SF) [.gpr 12] []) (.flag .SF)) #v[12]
    (.letOp (n := 57) (.out (π.pc code 50) (cmpR32Imm8Effect (π.pc code 50) 4 12 0x3f) (EffectPart.reads (.flag .OF) [.gpr 12] []) (.flag .OF)) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (cmpR32Imm8Effect (π.pc code 50) 4 12 0x3f) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 18, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR32M32Effect (π.pc code 47) 10 (.sib 4 none 0 (.d8 0x2c))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 47) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 47) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 48) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 48) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 57), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64M64Effect (π.pc code 39) 1 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 39) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 39) 1 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 40) (movR64M64Effect (π.pc code 40) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 40) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 40) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 41) (movR32R32Effect (π.pc code 41) 3 8 10) (EffectPart.reads (.reg (.gpr 8)) [.gpr 10] []) (.reg (.gpr 8))) #v[10]
    (.letOp (n := 60) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR32R32Effect (π.pc code 41) 3 8 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 61) (.out (π.pc code 42) (movR64R64Effect (π.pc code 42) 9 15) (EffectPart.reads (.reg (.gpr 9)) [.gpr 15] []) (.reg (.gpr 9))) #v[15]
    (.letOp (n := 62) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR64R64Effect (π.pc code 42) 9 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 63) (.out (π.pc code 43) (movR64R64Effect (π.pc code 43) 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 64) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (movR64R64Effect (π.pc code 43) 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 65) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x2c)) s ((π.pc code 44) + BitVec.ofNat 64 5)) 4)) (movM32R32Effect (π.pc code 44) 10 (.sib 4 none 0 (.d8 0x2c))) (Reg.operands [.gpr 10, .gpr 4] [])) #v[10, 4]
    (.letOp (n := 66) (.exec (π.pc code 45) (ForAllInputs (DataStorePre (π.pc code 45) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 45) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 45) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 4]
    (.letOp (n := 67) (.out (π.pc code 46) (callEffect (fun _ => (π.sym "sift")) (π.pc code 47)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 46) (ForAllInputs (DataPushPre (π.pc code 46))) (callEffect (fun _ => (π.sym "sift")) (π.pc code 47)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 47⟩) #v[]
    (.terminate (.call ⟨.fn "sift", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 67), (5, 5), (6, 63), (7, 7), (8, 59), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (leaR64Effect (π.pc code 32) 0 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (leaR64Effect (π.pc code 32) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 33) (xorR32R32Effect (π.pc code 33) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (xorR32R32Effect (π.pc code 33) 3 13 13) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 34) (movR32Imm32Effect (π.pc code 34) 5 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32Imm32Effect (π.pc code 34) 5 3 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 35) (movR32Imm32Effect (π.pc code 35) 6 10 0x1) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR32Imm32Effect (π.pc code 35) 6 10 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 36) (ForAllInputs (DataStorePre (π.pc code 36) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 36) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 36) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 64) (.out (π.pc code 37) (leaR64Effect (π.pc code 37) 15 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (leaR64Effect (π.pc code 37) 15 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 55), (3, 59), (4, 4), (5, 5), (7, 7), (10, 61), (11, 11), (12, 12), (13, 57), (14, 14), (15, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (movR64R64Effect (π.pc code 24) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR64R64Effect (π.pc code 24) 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 25) (leaR64Effect (π.pc code 25) 0 (.sib 14 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14, .gpr 0] []) (.reg (.gpr 0))) #v[14, 0]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (leaR64Effect (π.pc code 25) 0 (.sib 14 (some 0) 0 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 59) (.out (π.pc code 26) (addR64Imm8Effect (π.pc code 26) 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (addR64Imm8Effect (π.pc code 26) 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 27) (addR64R64Effect (π.pc code 27) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 8] []) (.reg (.gpr 0))) #v[57, 8]
    (.letOp (n := 62) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (addR64R64Effect (π.pc code 27) 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[57, 8]
    (.letOp (n := 63) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 1] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 8 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 65) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.base 2 (.d8 0xf8)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 29) 0 (.base 2 (.d8 0xf8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[61, 59]
    (.letOp (n := 66) (.out (π.pc code 30) (cmpR64R64Effect (π.pc code 30) 0 6) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 6] []) (.flag .CF)) #v[61, 6]
    (.letOp (n := 67) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (cmpR64R64Effect (π.pc code 30) 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[61, 6]
    (.letOp (n := 68) (.pure (condOp 2)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 2, RegMap.args [(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (16, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 3, RegMap.args [(0, 61), (1, 55), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 63), (11, 11), (12, 12), (14, 14), (16, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movqXmmR64Effect (π.pc code 12) 5 0 2) (EffectPart.reads (.reg (.xmm 0)) [.gpr 2] []) (.reg (.xmm 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movqXmmR64Effect (π.pc code 12) 5 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 14 2) (EffectPart.reads (.reg (.gpr 14)) [.gpr 2] []) (.reg (.gpr 14))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 14 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 15) (subR64R64Effect (π.pc code 15) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 2]
    (.letOp (n := 62) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (subR64R64Effect (π.pc code 15) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 2]
    (.letOp (n := 63) (.out (π.pc code 16) (punpcklqdqXmmXmmEffect (π.pc code 16) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[55, 55]
    (.letOp (n := 64) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (punpcklqdqXmmXmmEffect (π.pc code 16) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[55, 55]
    (.letOp (n := 65) (.out (π.pc code 17) (leaR64Effect (π.pc code 17) 2 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (leaR64Effect (π.pc code 17) 2 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 8 14) (EffectPart.reads (.reg (.gpr 8)) [.gpr 14] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 68) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 8 14) (Reg.operands [.gpr 14] [])) #v[59]
    (.letOp (n := 69) (.out (π.pc code 19) (leaR64Effect (π.pc code 19) 5 (.sib 7 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7, .gpr 0] []) (.reg (.gpr 5))) #v[7, 61]
    (.letOp (n := 70) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (leaR64Effect (π.pc code 19) 5 (.sib 7 (some 0) 0 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 61]
    (.letOp (n := 71) (.exec (π.pc code 20) (ForAllInputs (DataAlignedStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 20) 5 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[63, 4]
    (.letOp (n := 72) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 73) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 0 14) (Reg.operands [.gpr 14] [])) #v[59]
    (.letOp (n := 74) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (fun _ => nopEffect (π.pc code 22) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 75) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (fun _ => nopEffect (π.pc code 23) 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 72), (2, 65), (4, 4), (5, 69), (6, 6), (7, 7), (8, 67), (11, 11), (12, 12), (14, 59), (22, 22), (23, 63), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (imulR64R64Effect (π.pc code 1) 4 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2] []) (.reg (.gpr 6))) #v[6, 2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (imulR64R64Effect (π.pc code 1) 4 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 69) (.out (π.pc code 7) (subR64Imm32Effect (π.pc code 7) 4 0x348) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm32Effect (π.pc code 7) 4 0x348) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 8) (ForAllInputs (DataStorePre (π.pc code 8) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 8) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 8) 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 69]
    (.letOp (n := 72) (.exec (π.pc code 9) (ForAllInputs (DataStorePre (π.pc code 9) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 9) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 9) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 69]
    (.letOp (n := 73) (.out (π.pc code 10) (testR64R64Effect (π.pc code 10) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 74) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR64R64Effect (π.pc code 10) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[57, 57]
    (.letOp (n := 75) (.pure (condOp 4)) #v[73]
    (.terminate (.condBr (Fin.last 75) ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 69), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 73), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) (.node (b39 π) .nil .nil) .nil)) (.node (b11 π) (.node
    (b19 π) (.node (b35 π) .nil .nil) .nil) (.node (b27 π) .nil .nil))) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π) .nil .nil)) (.node
    (b13 π) (.node (b21 π) (.node (b37 π) .nil .nil) .nil) (.node (b29 π) .nil .nil)))) (.node
    (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) .nil .nil) .nil) (.node
    (b24 π) (.node (b40 π) .nil .nil) .nil)) (.node (b12 π) (.node (b20 π) (.node
    (b36 π) .nil .nil) .nil) (.node (b28 π) .nil .nil))) (.node (b6 π) (.node (b10 π) (.node
    (b18 π) (.node (b34 π) .nil .nil) .nil) (.node (b26 π) .nil .nil)) (.node (b14 π) (.node
    (b22 π) (.node (b38 π) .nil .nil) .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__qsort_r", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x410620 : Nat := 0
noncomputable abbrev block_0x410648 : Nat := 1
noncomputable abbrev block_0x410680 : Nat := 2
noncomputable abbrev block_0x41069a : Nat := 3
noncomputable abbrev block_0x4106b9 : Nat := 4
noncomputable abbrev block_0x4106db : Nat := 5
noncomputable abbrev block_0x4106ea : Nat := 6
noncomputable abbrev block_0x4106f4 : Nat := 7
noncomputable abbrev block_0x41071e : Nat := 8
noncomputable abbrev block_0x410721 : Nat := 9
noncomputable abbrev block_0x41072a : Nat := 10
noncomputable abbrev block_0x410735 : Nat := 11
noncomputable abbrev block_0x41074d : Nat := 12
noncomputable abbrev block_0x41077f : Nat := 13
noncomputable abbrev block_0x41078b : Nat := 14
noncomputable abbrev block_0x410795 : Nat := 15
noncomputable abbrev block_0x4107aa : Nat := 16
noncomputable abbrev block_0x4107cc : Nat := 17
noncomputable abbrev block_0x4107f2 : Nat := 18
noncomputable abbrev block_0x410813 : Nat := 19
noncomputable abbrev block_0x410845 : Nat := 20
noncomputable abbrev block_0x410856 : Nat := 21
noncomputable abbrev block_0x41085c : Nat := 22
noncomputable abbrev block_0x410866 : Nat := 23
noncomputable abbrev block_0x410897 : Nat := 24
noncomputable abbrev block_0x4108ca : Nat := 25
noncomputable abbrev block_0x4108eb : Nat := 26
noncomputable abbrev block_0x41090e : Nat := 27
noncomputable abbrev block_0x41091b : Nat := 28
noncomputable abbrev block_0x410924 : Nat := 29
noncomputable abbrev block_0x410932 : Nat := 30
noncomputable abbrev block_0x410940 : Nat := 31
noncomputable abbrev block_0x410948 : Nat := 32
noncomputable abbrev block_0x410961 : Nat := 33
noncomputable abbrev block_0x410967 : Nat := 34
noncomputable abbrev block_0x410979 : Nat := 35
noncomputable abbrev block_0x410991 : Nat := 36
noncomputable abbrev block_0x410994 : Nat := 37
noncomputable abbrev block_0x41099e : Nat := 38
noncomputable abbrev block_0x4109a4 : Nat := 39
noncomputable abbrev block_0x4109ad : Nat := 40

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 41 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 41 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__qsort_r
