/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cmpxchg
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.nontrivial_free

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x53, 0x48, 0x89, 0xFB, 0x89, 0xF1, 0x66, 0x48, 0x0F, 0x6E, 0xC7, 0xBE, 0x01, 0x00, 0x00, 0x00,
    0x66, 0x0F, 0x6C, 0xC0, 0xD3, 0xE6, 0x48, 0x83, 0xEC, 0x10, 0x44, 0x0F, 0xB6, 0x43, 0x20, 0x0F,
    0xB7, 0x47, 0x20, 0x8B, 0x7F, 0x1C, 0x8B, 0x53, 0x18, 0x44, 0x89, 0xC1, 0x66, 0xC1, 0xE8, 0x06,
    0x45, 0x89, 0xC2, 0x09, 0xD7, 0x83, 0xE1, 0x1F, 0xBA, 0x02, 0x00, 0x00, 0x00, 0x83, 0xE0, 0x3F,
    0xD3, 0xE2, 0x44, 0x8D, 0x0C, 0x3E, 0x41, 0x83, 0xE2, 0x1F, 0x83, 0xEA, 0x01, 0x41, 0x39, 0xD1,
    0x74, 0x5E, 0x85, 0xFF, 0x75, 0x4C, 0x83, 0xF8, 0x2F, 0x7E, 0x01, 0xF4, 0x4C, 0x8D, 0x05, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x63, 0xD0, 0x49, 0x39, 0x5C, 0xD0, 0x50, 0x74, 0x35, 0x48, 0x83, 0x7B,
    0x08, 0x00, 0x74, 0x01, 0xF4, 0x48, 0x83, 0x3B, 0x00, 0x74, 0x01, 0xF4, 0x48, 0x83, 0xC2, 0x0A,
    0x49, 0x8B, 0x04, 0xD0, 0x48, 0x85, 0xC0, 0x0F, 0x84, 0xF1, 0x02, 0x00, 0x00, 0x48, 0x89, 0x43,
    0x08, 0x48, 0x8B, 0x00, 0x48, 0x89, 0x03, 0x48, 0x89, 0x58, 0x08, 0x48, 0x8B, 0x43, 0x08, 0x48,
    0x89, 0x18, 0xF0, 0x09, 0x73, 0x1C, 0x31, 0xC0, 0x31, 0xD2, 0x48, 0x83, 0xC4, 0x10, 0x5B, 0xC3,
    0x41, 0x83, 0xE0, 0x20, 0x74, 0x9C, 0x4C, 0x8B, 0x4B, 0x08, 0x83, 0xF8, 0x2F, 0x0F, 0x8F, 0xED,
    0x00, 0x00, 0x00, 0x48, 0x8B, 0x53, 0x20, 0x84, 0xC9, 0x75, 0x48, 0x48, 0x81, 0xFA, 0xFF, 0x0F,
    0x00, 0x00, 0x0F, 0x86, 0xCB, 0x00, 0x00, 0x00, 0x48, 0x81, 0xE2, 0x00, 0xF0, 0xFF, 0xFF, 0x4C,
    0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x4A, 0xF0, 0x48, 0x63, 0xD0, 0x45, 0x0F, 0xB7,
    0x04, 0x50, 0x41, 0xC1, 0xE0, 0x04, 0x4D, 0x63, 0xC0, 0x4C, 0x39, 0xC1, 0x73, 0x25, 0x4D, 0x85,
    0xC9, 0x0F, 0x85, 0xB6, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x05,
    0x01, 0x00, 0x00, 0x48, 0x81, 0xFA, 0xFF, 0x0F, 0x00, 0x00, 0x0F, 0x86, 0x83, 0x00, 0x00, 0x00,
    0x48, 0x63, 0xD0, 0x4C, 0x39, 0xCB, 0x74, 0x1A, 0x4C, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x4D,
    0x85, 0xC9, 0x0F, 0x84, 0xE0, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x44, 0xD0, 0x50, 0xE9, 0x8C, 0x00,
    0x00, 0x00, 0x83, 0xE8, 0x07, 0x4C, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x83, 0xF8, 0x1F, 0x76,
    0x13, 0x49, 0x8B, 0x44, 0xD0, 0x50, 0x49, 0xC7, 0x44, 0xD0, 0x50, 0x00, 0x00, 0x00, 0x00, 0xE9,
    0x86, 0x00, 0x00, 0x00, 0x48, 0x98, 0x41, 0x80, 0xBC, 0x00, 0x70, 0x03, 0x00, 0x00, 0x63, 0x76,
    0xE0, 0x41, 0x8D, 0x4A, 0x01, 0x48, 0x63, 0xC1, 0x48, 0x8D, 0x04, 0xC0, 0x49, 0x39, 0x84, 0xD0,
    0xD0, 0x01, 0x00, 0x00, 0x72, 0x05, 0x83, 0xF9, 0x13, 0x7E, 0xC6, 0x85, 0xFF, 0x0F, 0x85, 0x0F,
    0xFF, 0xFF, 0xFF, 0x4D, 0x39, 0x4C, 0xD0, 0x50, 0x0F, 0x85, 0xD6, 0xFE, 0xFF, 0xFF, 0xE9, 0xFF,
    0xFE, 0xFF, 0xFF, 0x48, 0x63, 0xD0, 0x4D, 0x85, 0xC9, 0x75, 0x12, 0xE9, 0x57, 0xFF, 0xFF, 0xFF,
    0x4D, 0x85, 0xC9, 0x74, 0x72, 0xF4, 0x4C, 0x8B, 0x4B, 0x08, 0x48, 0x63, 0xD0, 0x4C, 0x8D, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x44, 0xD0, 0x50, 0x4C, 0x39, 0xCB, 0x74, 0x88, 0x48, 0x8B,
    0x0B, 0x4C, 0x89, 0x49, 0x08, 0x48, 0x8B, 0x0B, 0x49, 0x89, 0x09, 0x48, 0x8D, 0x4A, 0x0A, 0x49,
    0x3B, 0x5C, 0xD0, 0x50, 0x0F, 0x84, 0xC8, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC9, 0x0F, 0x11,
    0x0B, 0x48, 0x39, 0xC3, 0x0F, 0x84, 0xC5, 0x00, 0x00, 0x00, 0x0F, 0xB7, 0x43, 0x20, 0x66, 0xC1,
    0xE8, 0x06, 0x83, 0xE0, 0x3F, 0x83, 0xF8, 0x2F, 0x7F, 0x1D, 0x0F, 0xB6, 0x4B, 0x20, 0x48, 0x63,
    0xD0, 0x41, 0x89, 0xCA, 0x41, 0x83, 0xE2, 0x1F, 0x41, 0x8D, 0x4A, 0x01, 0x48, 0x63, 0xC9, 0x49,
    0x29, 0x8C, 0xD0, 0xD0, 0x01, 0x00, 0x00, 0x48, 0x81, 0x7B, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x0F,
    0x86, 0x05, 0x01, 0x00, 0x00, 0x0F, 0xB6, 0x15, 0x00, 0x00, 0x00, 0x00, 0x8D, 0x4A, 0x01, 0x80,
    0xFA, 0xFF, 0x0F, 0x84, 0xC4, 0x00, 0x00, 0x00, 0x83, 0xE8, 0x07, 0x88, 0x0D, 0x00, 0x00, 0x00,
    0x00, 0x83, 0xF8, 0x1F, 0x77, 0x10, 0x48, 0x98, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x88,
    0x8C, 0x02, 0x50, 0x03, 0x00, 0x00, 0x48, 0x8B, 0x53, 0x20, 0x48, 0x8B, 0x43, 0x10, 0x48, 0x81,
    0xE2, 0x00, 0xF0, 0xFF, 0xFF, 0x66, 0x0F, 0xEF, 0xC9, 0x48, 0xC7, 0x43, 0x20, 0x00, 0x00, 0x00,
    0x00, 0x0F, 0x11, 0x0B, 0x0F, 0x11, 0x4B, 0x10, 0x48, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x85, 0xC9, 0x0F, 0x84, 0xD7, 0x00, 0x00, 0x00, 0x48, 0x89, 0x4B, 0x08, 0x48, 0x8B, 0x09, 0x48,
    0x89, 0x0B, 0x48, 0x89, 0x59, 0x08, 0x48, 0x8B, 0x4B, 0x08, 0x48, 0x89, 0x19, 0xE9, 0xF8, 0xFD,
    0xFF, 0xFF, 0x48, 0x8B, 0x73, 0x08, 0x49, 0x89, 0x34, 0xC8, 0xE9, 0x2B, 0xFF, 0xFF, 0xFF, 0x49,
    0x8B, 0x74, 0xD0, 0x50, 0x48, 0x85, 0xF6, 0x0F, 0x84, 0x2D, 0xFF, 0xFF, 0xFF, 0x8B, 0x46, 0x18,
    0x85, 0xC0, 0x74, 0x01, 0xF4, 0x48, 0x8B, 0x46, 0x10, 0xBF, 0x02, 0x00, 0x00, 0x00, 0x4C, 0x8D,
    0x4E, 0x1C, 0x0F, 0xB6, 0x48, 0x08, 0xD3, 0xE7, 0x44, 0x8D, 0x57, 0xFF, 0xF7, 0xDF, 0x8B, 0x56,
    0x1C, 0x89, 0xD1, 0x89, 0xD0, 0x21, 0xF9, 0xF0, 0x41, 0x0F, 0xB1, 0x09, 0x39, 0xC2, 0x75, 0xEE,
    0x41, 0x21, 0xD2, 0x44, 0x89, 0x56, 0x18, 0xE9, 0xEE, 0xFE, 0xFF, 0xFF, 0x48, 0x8D, 0x15, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x8D, 0x4A, 0x20, 0xEB, 0x12, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0xC6, 0x02, 0x00, 0x48, 0x83, 0xC2, 0x02, 0xC6, 0x42, 0xFF, 0x00, 0x48, 0x39, 0xCA, 0x75, 0xF0,
    0xB9, 0x01, 0x00, 0x00, 0x00, 0xE9, 0x0E, 0xFF, 0xFF, 0xFF, 0x4C, 0x8B, 0x4B, 0x10, 0x0F, 0x29,
    0x04, 0x24, 0x4C, 0x89, 0xCF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0F, 0xB6, 0x71, 0xFD, 0x48,
    0x89, 0xC7, 0x48, 0x8B, 0x43, 0x10, 0x83, 0xE6, 0x1F, 0x48, 0xC7, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x6F, 0x04, 0x24, 0xE9, 0x06, 0xFF, 0xFF, 0xFF, 0x0F,
    0x11, 0x03, 0x48, 0x89, 0x1D, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x2C, 0xFD, 0xFF, 0xFF, 0x0F, 0x11,
    0x03, 0x49, 0x89, 0x1C, 0xD0, 0xE9, 0x18, 0xFD, 0xFF, 0xFF]
  instrs := [(0x0, 1), (0x1, 3), (0x4, 2), (0x6, 5), (0xb, 5), (0x10, 4), (0x14, 2), (0x16, 4),
    (0x1a, 5), (0x1f, 4), (0x23, 3), (0x26, 3), (0x29, 3), (0x2c, 4), (0x30, 3), (0x33, 2),
    (0x35, 3), (0x38, 5), (0x3d, 3), (0x40, 2), (0x42, 4), (0x46, 4), (0x4a, 3), (0x4d, 3),
    (0x50, 2), (0x52, 2), (0x54, 2), (0x56, 3), (0x59, 2), (0x5b, 1), (0x5c, 7), (0x63, 3),
    (0x66, 5), (0x6b, 2), (0x6d, 5), (0x72, 2), (0x74, 1), (0x75, 4), (0x79, 2), (0x7b, 1),
    (0x7c, 4), (0x80, 4), (0x84, 3), (0x87, 6), (0x8d, 4), (0x91, 3), (0x94, 3), (0x97, 4),
    (0x9b, 4), (0x9f, 3), (0xa2, 4), (0xa6, 2), (0xa8, 2), (0xaa, 4), (0xae, 1), (0xaf, 1),
    (0xb0, 4), (0xb4, 2), (0xb6, 4), (0xba, 3), (0xbd, 6), (0xc3, 4), (0xc7, 2), (0xc9, 2),
    (0xcb, 7), (0xd2, 6), (0xd8, 7), (0xdf, 7), (0xe6, 4), (0xea, 3), (0xed, 5), (0xf2, 4),
    (0xf6, 3), (0xf9, 3), (0xfc, 2), (0xfe, 3), (0x101, 6), (0x107, 7), (0x10e, 5), (0x113, 7),
    (0x11a, 6), (0x120, 3), (0x123, 3), (0x126, 2), (0x128, 7), (0x12f, 3), (0x132, 6), (0x138, 5),
    (0x13d, 5), (0x142, 3), (0x145, 7), (0x14c, 3), (0x14f, 2), (0x151, 5), (0x156, 9), (0x15f, 5),
    (0x164, 2), (0x166, 9), (0x16f, 2), (0x171, 4), (0x175, 3), (0x178, 4), (0x17c, 8), (0x184, 2),
    (0x186, 3), (0x189, 2), (0x18b, 2), (0x18d, 6), (0x193, 5), (0x198, 6), (0x19e, 5), (0x1a3, 3),
    (0x1a6, 3), (0x1a9, 2), (0x1ab, 5), (0x1b0, 3), (0x1b3, 2), (0x1b5, 1), (0x1bd, 7), (0x1c4, 5),
    (0x1c9, 3), (0x1cc, 2), (0x1ce, 3), (0x1d1, 4), (0x1d5, 3), (0x1d8, 3), (0x1db, 4), (0x1df, 5),
    (0x1e4, 6), (0x1ea, 4), (0x1ee, 3), (0x1f1, 3), (0x1f4, 6), (0x1fa, 4), (0x1fe, 4), (0x202, 3),
    (0x205, 3), (0x208, 2), (0x20a, 4), (0x20e, 3), (0x211, 3), (0x214, 4), (0x218, 4), (0x21c, 3),
    (0x21f, 8), (0x227, 8), (0x22f, 6), (0x235, 7), (0x23c, 3), (0x23f, 3), (0x242, 6), (0x248, 3),
    (0x24b, 6), (0x251, 3), (0x254, 2), (0x256, 2), (0x258, 7), (0x25f, 7), (0x266, 4), (0x26a, 4),
    (0x26e, 7), (0x275, 4), (0x279, 8), (0x281, 3), (0x284, 4), (0x288, 7), (0x28f, 3), (0x292, 6),
    (0x298, 4), (0x29c, 3), (0x29f, 3), (0x2a2, 4), (0x2a6, 4), (0x2aa, 3), (0x2ad, 5), (0x2b2, 4),
    (0x2b6, 4), (0x2ba, 5), (0x2bf, 5), (0x2c4, 3), (0x2c7, 6), (0x2cd, 3), (0x2d0, 2), (0x2d2, 2),
    (0x2d4, 1), (0x2d5, 4), (0x2d9, 5), (0x2de, 4), (0x2e2, 4), (0x2e6, 2), (0x2e8, 4), (0x2ec, 2),
    (0x2ee, 3), (0x2f1, 2), (0x2f3, 2), (0x2f5, 2), (0x2f7, 5), (0x2fc, 2), (0x2fe, 2), (0x300, 3),
    (0x303, 4), (0x307, 5), (0x30c, 7), (0x313, 4), (0x317, 2), (0x320, 3), (0x323, 4), (0x327, 4),
    (0x32b, 3), (0x32e, 2), (0x330, 5), (0x335, 5), (0x33a, 4), (0x33e, 4), (0x342, 3), (0x345, 5),
    (0x34a, 5), (0x34f, 3), (0x352, 4), (0x356, 3), (0x359, 7), (0x360, 5), (0x365, 5), (0x36a, 5),
    (0x36f, 3), (0x372, 7), (0x379, 5), (0x37e, 3), (0x381, 4), (0x385, 5)]
  relocs := [⟨0x5f, .pc32, "__malloc_context", (-4)⟩, ⟨0xe2, .pc32, "__malloc_size_classes", (-4)⟩,
    ⟨0x10a, .pc32, "__malloc_context", (-4)⟩, ⟨0x12b, .pc32, "__malloc_context", (-4)⟩,
    ⟨0x148, .pc32, "__malloc_context", (-4)⟩, ⟨0x1c0, .pc32, "__malloc_context", (-4)⟩,
    ⟨0x238, .pc32, "__malloc_context", 908⟩, ⟨0x24d, .pc32, "__malloc_context", 908⟩,
    ⟨0x25b, .pc32, "__malloc_context", (-4)⟩, ⟨0x28b, .pc32, "__malloc_context", 12⟩,
    ⟨0x30f, .pc32, "__malloc_context", 844⟩, ⟨0x346, .plt32, "get_meta", (-4)⟩,
    ⟨0x361, .plt32, "nontrivial_free", (-4)⟩, ⟨0x375, .pc32, "__malloc_context", 12⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x6 (.node 0x16 (.node 0x33 (.node 0x63 (.node 0xc9
    (.node 0x1df .nil .nil) (.node 0x2ec .nil .nil)) (.node 0x15f (.node 0x26a .nil .nil)
    (.node 0x36a .nil .nil))) (.node 0x97 (.node 0x113 (.node 0x21c .nil .nil)
    (.node 0x327 .nil .nil)) (.node 0x1a3 (.node 0x2b2 .nil .nil) .nil))) (.node 0x4d (.node 0x7b
    (.node 0xf2 (.node 0x202 .nil .nil) (.node 0x300 .nil .nil)) (.node 0x184
    (.node 0x292 .nil .nil) .nil)) (.node 0xaf (.node 0x138 (.node 0x248 .nil .nil)
    (.node 0x345 .nil .nil)) (.node 0x1c4 (.node 0x2d2 .nil .nil) .nil)))) (.node 0x26 (.node 0x40
    (.node 0x72 (.node 0xdf (.node 0x1f1 .nil .nil) (.node 0x2f5 .nil .nil)) (.node 0x171
    (.node 0x281 .nil .nil) (.node 0x37e .nil .nil))) (.node 0xa6 (.node 0x126
    (.node 0x235 .nil .nil) (.node 0x335 .nil .nil)) (.node 0x1b0 (.node 0x2c4 .nil .nil) .nil)))
    (.node 0x56 (.node 0x87 (.node 0xfe (.node 0x20e .nil .nil) (.node 0x313 .nil .nil))
    (.node 0x18d (.node 0x2a2 .nil .nil) .nil)) (.node 0xba (.node 0x14c (.node 0x256 .nil .nil)
    (.node 0x356 .nil .nil)) (.node 0x1d1 (.node 0x2de .nil .nil) .nil))))) (.node 0x10
    (.node 0x1f (.node 0x38 (.node 0x6b (.node 0xd2 (.node 0x1ea .nil .nil)
    (.node 0x2f1 .nil .nil)) (.node 0x166 (.node 0x275 .nil .nil) (.node 0x372 .nil .nil)))
    (.node 0x9f (.node 0x120 (.node 0x227 .nil .nil) (.node 0x32e .nil .nil)) (.node 0x1a9
    (.node 0x2ba .nil .nil) .nil))) (.node 0x52 (.node 0x80 (.node 0xf9 (.node 0x208 .nil .nil)
    (.node 0x307 .nil .nil)) (.node 0x189 (.node 0x29c .nil .nil) .nil)) (.node 0xb4 (.node 0x142
    (.node 0x251 .nil .nil) (.node 0x34f .nil .nil)) (.node 0x1cc (.node 0x2d5 .nil .nil) .nil))))
    (.node 0x2c (.node 0x46 (.node 0x75 (.node 0xea (.node 0x1fa .nil .nil)
    (.node 0x2fc .nil .nil)) (.node 0x178 (.node 0x288 .nil .nil) (.node 0x385 .nil .nil)))
    (.node 0xaa (.node 0x12f (.node 0x23f .nil .nil) (.node 0x33e .nil .nil)) (.node 0x1b5
    (.node 0x2cd .nil .nil) .nil))) (.node 0x5b (.node 0x91 (.node 0x107 (.node 0x214 .nil .nil)
    (.node 0x320 .nil .nil)) (.node 0x198 (.node 0x2aa .nil .nil) .nil)) (.node 0xc3 (.node 0x151
    (.node 0x25f .nil .nil) (.node 0x360 .nil .nil)) (.node 0x1d8
    (.node 0x2e6 .nil .nil) .nil)))))) (.node 0x4 (.node 0xb (.node 0x1a (.node 0x35 (.node 0x66
    (.node 0xcb (.node 0x1e4 .nil .nil) (.node 0x2ee .nil .nil)) (.node 0x164
    (.node 0x26e .nil .nil) (.node 0x36f .nil .nil))) (.node 0x9b (.node 0x11a
    (.node 0x21f .nil .nil) (.node 0x32b .nil .nil)) (.node 0x1a6 (.node 0x2b6 .nil .nil) .nil)))
    (.node 0x50 (.node 0x7c (.node 0xf6 (.node 0x205 .nil .nil) (.node 0x303 .nil .nil))
    (.node 0x186 (.node 0x298 .nil .nil) .nil)) (.node 0xb0 (.node 0x13d (.node 0x24b .nil .nil)
    (.node 0x34a .nil .nil)) (.node 0x1c9 (.node 0x2d4 .nil .nil) .nil)))) (.node 0x29 (.node 0x42
    (.node 0x74 (.node 0xe6 (.node 0x1f4 .nil .nil) (.node 0x2f7 .nil .nil)) (.node 0x175
    (.node 0x284 .nil .nil) (.node 0x381 .nil .nil))) (.node 0xa8 (.node 0x128
    (.node 0x23c .nil .nil) (.node 0x33a .nil .nil)) (.node 0x1b3 (.node 0x2c7 .nil .nil) .nil)))
    (.node 0x59 (.node 0x8d (.node 0x101 (.node 0x211 .nil .nil) (.node 0x317 .nil .nil))
    (.node 0x193 (.node 0x2a6 .nil .nil) .nil)) (.node 0xbd (.node 0x14f (.node 0x258 .nil .nil)
    (.node 0x359 .nil .nil)) (.node 0x1d5 (.node 0x2e2 .nil .nil) .nil))))) (.node 0x14
    (.node 0x23 (.node 0x3d (.node 0x6d (.node 0xd8 (.node 0x1ee .nil .nil)
    (.node 0x2f3 .nil .nil)) (.node 0x16f (.node 0x279 .nil .nil) (.node 0x379 .nil .nil)))
    (.node 0xa2 (.node 0x123 (.node 0x22f .nil .nil) (.node 0x330 .nil .nil)) (.node 0x1ab
    (.node 0x2bf .nil .nil) .nil))) (.node 0x54 (.node 0x84 (.node 0xfc (.node 0x20a .nil .nil)
    (.node 0x30c .nil .nil)) (.node 0x18b (.node 0x29f .nil .nil) .nil)) (.node 0xb6 (.node 0x145
    (.node 0x254 .nil .nil) (.node 0x352 .nil .nil)) (.node 0x1ce (.node 0x2d9 .nil .nil) .nil))))
    (.node 0x30 (.node 0x4a (.node 0x79 (.node 0xed (.node 0x1fe .nil .nil)
    (.node 0x2fe .nil .nil)) (.node 0x17c (.node 0x28f .nil .nil) .nil)) (.node 0xae (.node 0x132
    (.node 0x242 .nil .nil) (.node 0x342 .nil .nil)) (.node 0x1bd (.node 0x2d0 .nil .nil) .nil)))
    (.node 0x5c (.node 0x94 (.node 0x10e (.node 0x218 .nil .nil) (.node 0x323 .nil .nil))
    (.node 0x19e (.node 0x2ad .nil .nil) .nil)) (.node 0xc7 (.node 0x156 (.node 0x266 .nil .nil)
    (.node 0x365 .nil .nil)) (.node 0x1db (.node 0x2e8 .nil .nil) .nil)))))))
  firsts := (.node 0x0 (.node 0xd (.node 0x1b (.node 0x24 (.node 0x3a (.node 0x68
    (.node 0xd4 .nil .nil) .nil) (.node 0x97 .nil .nil)) (.node 0x52 (.node 0x76 .nil .nil)
    (.node 0xb8 .nil .nil))) (.node 0x2c (.node 0x4b (.node 0x6f (.node 0xe3 .nil .nil) .nil)
    (.node 0xa8 .nil .nil)) (.node 0x5d (.node 0x8a .nil .nil) (.node 0xca .nil .nil))))
    (.node 0x1e (.node 0x27 (.node 0x40 (.node 0x6c (.node 0xde .nil .nil) .nil)
    (.node 0x9e .nil .nil)) (.node 0x57 (.node 0x81 .nil .nil) (.node 0xc0 .nil .nil)))
    (.node 0x35 (.node 0x4f (.node 0x73 .nil .nil) (.node 0xb2 .nil .nil)) (.node 0x60
    (.node 0x91 .nil .nil) (.node 0xd0 .nil .nil))))) (.node 0x19 (.node 0x1d (.node 0x25
    (.node 0x3d (.node 0x6a (.node 0xd8 .nil .nil) .nil) (.node 0x9b .nil .nil)) (.node 0x54
    (.node 0x7a .nil .nil) (.node 0xb9 .nil .nil))) (.node 0x32 (.node 0x4d (.node 0x72 .nil .nil)
    (.node 0xaf .nil .nil)) (.node 0x5e (.node 0x8e .nil .nil) (.node 0xcd .nil .nil))))
    (.node 0x22 (.node 0x28 (.node 0x42 (.node 0x6e (.node 0xe0 .nil .nil) .nil)
    (.node 0xa1 .nil .nil)) (.node 0x59 (.node 0x85 .nil .nil) (.node 0xc7 .nil .nil)))
    (.node 0x38 (.node 0x51 (.node 0x75 .nil .nil) (.node 0xb5 .nil .nil)) (.node 0x63
    (.node 0x93 .nil .nil) (.node 0xd2 .nil .nil))))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0fbff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]
    (.node [4, 1] (.node [0] (.node [2, 4, 1] (.node [4, 1] (.node [2, 1, 2, 3] .nil .nil) .nil)
    (.node [2, 1, 3, 1] .nil .nil)) (.node [2, 1] (.node [2, 2, 2, 1] .nil .nil)
    (.node [0] .nil .nil))) (.node [1, 2, 1, 1, 2, 1] (.node [2, 1] (.node [2, 2, 1]
    (.node [1, 1, 0] .nil .nil) .nil) (.node [1, 2, 1, 1, 2, 1, 0] .nil .nil)) (.node [2]
    (.node [2, 2, 2, 2] .nil .nil) (.node [2, 2, 0] .nil .nil)))) (.node [2, 2, 2, 1] (.node [0]
    (.node [3, 1] (.node [2, 1] (.node [2, 0] .nil .nil) .nil) (.node [2, 2, 2] .nil .nil))
    (.node [2, 0] (.node [2, 1, 2, 1] .nil .nil) (.node [2, 2, 2, 2, 2, 2, 1] .nil .nil)))
    (.node [2, 3, 3] (.node [3, 1] (.node [2, 1] .nil .nil) (.node [2, 2, 1] .nil .nil))
    (.node [2, 3, 1] (.node [3, 1] .nil .nil) (.node [2, 1] .nil .nil))))) (.node [2, 1]
    (.node [0] (.node [2, 1] (.node [2, 2, 1] (.node [2, 1]
    (.node [2, 2, 2, 2, 1, 3] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 2, 1]
    (.node [2, 1, 2, 1, 2, 2, 1] .nil .nil) (.node [2, 2, 2, 2, 2, 2, 2] .nil .nil)))
    (.node [1, 2, 2] (.node [2, 0] (.node [0] .nil .nil) (.node [2, 1, 0] .nil .nil))
    (.node [1, 0] (.node [2, 2, 1] .nil .nil) (.node [1, 2, 1] .nil .nil)))) (.node [2, 1]
    (.node [2, 2, 2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [0]
    (.node [1, 1, 0] .nil .nil) .nil) (.node [2, 1, 1, 1, 2, 2, 1] .nil .nil)) (.node [2, 2, 3, 1]
    (.node [2, 2, 2, 4, 1] .nil .nil) (.node [2, 1, 0] .nil .nil))) (.node [3, 1] (.node [2]
    (.node [0] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 2, 2, 2, 1]
    (.node [2, 2, 2, 1] .nil .nil) (.node [2, 0] .nil .nil))))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ff40f8f8 (.node 0x6dff81ffc0f9ff (.node 0x6dff81ffc0fefb (.node 0x0
    (.node 0x6dff81ffc0fdff (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fd7f .nil .nil) .nil)
    (.node 0x6dff81ffc0fffb .nil .nil)) (.node 0x6dff81ffc0feff (.node 0x6dff81ffc0fefe .nil .nil)
    (.node 0x0 .nil .nil))) (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0feff
    (.node 0x6dff81ffc0fefb (.node 0x6dff81ffc0fffe .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fbf9 .nil .nil)
    (.node 0x6dff81ffc0fff9 .nil .nil)))) (.node 0x6dff81ffc0fefb (.node 0x0
    (.node 0x6dff81ffc0feff (.node 0x6dff81ffc0fffe (.node 0x6dff81ff40fffd .nil .nil) .nil)
    (.node 0x6dff81ffc0fff8 .nil .nil)) (.node 0x6dff81ffc0fffc (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0fff8 .nil .nil))) (.node 0x6dff81ffc0fff7 (.node 0x6dff81ffc0feff
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ffbe .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)))))
    (.node 0x6dff81ffc0fffb (.node 0x0 (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fefb
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fb3f .nil .nil) .nil)
    (.node 0x6dff81ffc0fffb .nil .nil)) (.node 0x6dff81ffc0fefd (.node 0x6dff81ffc0fffd .nil .nil)
    (.node 0x6dff81ffc0f978 .nil .nil))) (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0fefd
    (.node 0x6dff81ffc0fefd .nil .nil) (.node 0x6dff81ffc0ffbf .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffd .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fefd
    (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc0fffd .nil .nil)) (.node 0x6dff81ffc0feff (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fefb
    (.node 0x0 .nil .nil) (.node 0x6dff81ffc0f978 .nil .nil)) (.node 0x6dff81ffc0fffc
    (.node 0x6dff81ffc0fff9 .nil .nil) (.node 0x6dff81ffc0fff9 .nil .nil))))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b67 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 227) (ForAllInputs (DataStorePre (π.pc code 227) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 227) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 227) 3 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.letOp (n := 56) (.exec (π.pc code 228) (ForAllInputs (DataStorePre (π.pc code 228) (fun s => AddrMode.addr (.sib 8 (some 2) 3 .none) s ((π.pc code 228) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 228) 3 (.sib 8 (some 2) 3 .none)) (Reg.operands [.gpr 3, .gpr 8, .gpr 2] [])) #v[3, 8, 2]
    (.terminate (.br ⟨.local 12, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b66 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 224) (ForAllInputs (DataStorePre (π.pc code 224) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 224) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 224) 3 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.letOp (n := 56) (.exec (π.pc code 225) (ForAllInputs (DataStorePre (π.pc code 225) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 225) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 225) 3 (.rip (π.rel32 code 13))) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b65 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 222) (movdqaXmmM128Effect (π.pc code 222) 5 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 222) (ForAllInputs (DataAlignedLoadPre (π.pc code 222) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 222) + BitVec.ofNat 64 5)) 16 16)) (movdqaXmmM128Effect (π.pc code 222) 5 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 50, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b64 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 216) (movzxR32M8Effect (π.pc code 216) 5 6 (.base 9 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 9] []) (.reg (.gpr 6))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 216) (ForAllInputs (DataLoadPre (π.pc code 216) (fun s => AddrMode.addr (.base 9 (.d8 0xfd)) s ((π.pc code 216) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 216) 5 6 (.base 9 (.d8 0xfd))) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 217) (movR64R64Effect (π.pc code 217) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (movR64R64Effect (π.pc code 217) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 218) (movR64M64Effect (π.pc code 218) 0 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 218) (ForAllInputs (DataLoadPre (π.pc code 218) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 218) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 218) 0 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 219) (andR32Imm8Effect (π.pc code 219) 3 6 0x1f) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 219) (fun s => s.RIP = (π.pc code 219)) (andR32Imm8Effect (π.pc code 219) 3 6 0x1f) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 220) (ForAllInputs (DataStorePre (π.pc code 220) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 220) + BitVec.ofNat 64 7)) 8)) (movM64Imm32Effect (π.pc code 220) (.base 0 .none) 0x0) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 221) (callEffect (fun _ => (π.sym "nontrivial_free")) (π.pc code 222)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 221) (ForAllInputs (DataPushPre (π.pc code 221))) (callEffect (fun _ => (π.sym "nontrivial_free")) (π.pc code 222)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 222⟩) #v[]
    (.terminate (.call ⟨.fn "nontrivial_free", RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 64), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 65, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b63 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 212) (movR64M64Effect (π.pc code 212) 9 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 3] []) (.reg (.gpr 9))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 212) (ForAllInputs (DataLoadPre (π.pc code 212) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 212) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 212) 9 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 213) (ForAllInputs (DataAlignedStorePre (π.pc code 213) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 213) + BitVec.ofNat 64 4)) 16 16)) (movapsM128XmmEffect (π.pc code 213) 4 0 (.sib 4 none 0 .none)) (Reg.operands [.xmm 0, .gpr 4] [])) #v[23, 4]
    (.letOp (n := 58) (.out (π.pc code 214) (movR64R64Effect (π.pc code 214) 7 9) (EffectPart.reads (.reg (.gpr 7)) [.gpr 9] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 214) (fun s => s.RIP = (π.pc code 214)) (movR64R64Effect (π.pc code 214) 7 9) (Reg.operands [.gpr 9] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 215) (callEffect (fun _ => (π.sym "get_meta")) (π.pc code 216)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 215) (ForAllInputs (DataPushPre (π.pc code 215))) (callEffect (fun _ => (π.sym "get_meta")) (π.pc code 216)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 216⟩) #v[]
    (.terminate (.call ⟨.fn "get_meta", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 58), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 64, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b62 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 210) (movR32Imm32Effect (π.pc code 210) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 210) (fun s => s.RIP = (π.pc code 210)) (movR32Imm32Effect (π.pc code 210) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 47, RegMap.args [(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b61 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 208) (cmpR64R64Effect (π.pc code 208) 2 1) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 1] []) (.flag .ZF)) #v[2, 1]
    (.letOp (n := 56) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (cmpR64R64Effect (π.pc code 208) 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[2, 1]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 60, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 62, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 205) (ForAllInputs (DataStorePre (π.pc code 205) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 205) + BitVec.ofNat 64 3)) 1)) (movM8Imm8Effect (π.pc code 205) (.base 2 .none) 0x0) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 56) (.out (π.pc code 206) (addR64Imm8Effect (π.pc code 206) 2 0x2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 206) (fun s => s.RIP = (π.pc code 206)) (addR64Imm8Effect (π.pc code 206) 2 0x2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 207) (ForAllInputs (DataStorePre (π.pc code 207) (fun s => AddrMode.addr (.base 2 (.d8 0xff)) s ((π.pc code 207) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 207) (.base 2 (.d8 0xff)) 0x0) (Reg.operands [.gpr 2] [])) #v[56]
    (.terminate (.br ⟨.local 61, RegMap.args [(0, 0), (1, 1), (2, 56), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 202) (leaR64Effect (π.pc code 202) 2 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (leaR64Effect (π.pc code 202) 2 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 203) (leaR64Effect (π.pc code 203) 1 (.base 2 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (leaR64Effect (π.pc code 203) 1 (.base 2 (.d8 0x20))) (Reg.operands [.gpr 2] [])) #v[55]
    (.terminate (.br ⟨.local 61, RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 199) (andR32R32Effect (π.pc code 199) 3 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 2] []) (.reg (.gpr 10))) #v[10, 2]
    (.letOp (n := 56) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (andR32R32Effect (π.pc code 199) 3 10 2) (Reg.operands [.gpr 10, .gpr 2] [])) #v[10, 2]
    (.letOp (n := 57) (.exec (π.pc code 200) (ForAllInputs (DataStorePre (π.pc code 200) (fun s => AddrMode.addr (.base 6 (.d8 0x18)) s ((π.pc code 200) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 200) 10 (.base 6 (.d8 0x18))) (Reg.operands [.gpr 10, .gpr 6] [])) #v[55, 6]
    (.terminate (.br ⟨.local 42, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 192) (movR32M32LowEffect (π.pc code 192) 2 (.base 6 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 192) (ForAllInputs (DataLoadPre (π.pc code 192) (fun s => AddrMode.addr (.base 6 (.d8 0x1c)) s ((π.pc code 192) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 192) 2 (.base 6 (.d8 0x1c))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 193) (movR32R32Effect (π.pc code 193) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (movR32R32Effect (π.pc code 193) 2 1 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 194) (movR32R32Effect (π.pc code 194) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 194) (fun s => s.RIP = (π.pc code 194)) (movR32R32Effect (π.pc code 194) 2 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 195) (andR32R32Effect (π.pc code 195) 2 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 7] []) (.reg (.gpr 1))) #v[57, 7]
    (.letOp (n := 62) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (andR32R32Effect (π.pc code 195) 2 1 7) (Reg.operands [.gpr 1, .gpr 7] [])) #v[57, 7]
    (.letOp (n := 63) (.out (π.pc code 196) (cmpxchgMRAtEffect (π.pc code 196) 5 32 1 (.base 9 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 0, .gpr 9] []) (.reg (.gpr 0))) #v[61, 59, 9]
    (.letOp (n := 64) (.exec (π.pc code 196) (ForAllInputs (DataLockedRmwPre (π.pc code 196) (fun s => AddrMode.addr (.base 9 .none) s ((π.pc code 196) + BitVec.ofNat 64 5)) 4)) (cmpxchgMRAtEffect (π.pc code 196) 5 32 1 (.base 9 .none)) (Reg.operands [.gpr 1, .gpr 0, .gpr 9] [])) #v[61, 59, 9]
    (.letOp (n := 65) (.out (π.pc code 197) (cmpR32R32Effect (π.pc code 197) 2 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[55, 63]
    (.letOp (n := 66) (.exec (π.pc code 197) (fun s => s.RIP = (π.pc code 197)) (cmpR32R32Effect (π.pc code 197) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 63]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 57, RegMap.args [(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 58, RegMap.args [(0, 63), (1, 61), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 185) (movR64M64Effect (π.pc code 185) 0 (.base 6 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 185) (ForAllInputs (DataLoadPre (π.pc code 185) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 185) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 185) 0 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 186) (movR32Imm32Effect (π.pc code 186) 5 7 0x2) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (movR32Imm32Effect (π.pc code 186) 5 7 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 187) (leaR64Effect (π.pc code 187) 9 (.base 6 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 6] []) (.reg (.gpr 9))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (leaR64Effect (π.pc code 187) 9 (.base 6 (.d8 0x1c))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 188) (movzxR32M8Effect (π.pc code 188) 4 1 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 188) (ForAllInputs (DataLoadPre (π.pc code 188) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 188) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 188) 4 1 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 189) (shlR32ClEffect (π.pc code 189) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (shlR32ClEffect (π.pc code 189) 2 7) (Reg.operands [.gpr 7, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 190) (leaR32Effect (π.pc code 190) 4 10 (.base 7 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 7] []) (.reg (.gpr 10))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (leaR32Effect (π.pc code 190) 4 10 (.base 7 (.d8 0xff))) (Reg.operands [.gpr 7] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 191) (negR32Effect (π.pc code 191) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (negR32Effect (π.pc code 191) 2 7) (Reg.operands [.gpr 7] [])) #v[63]
    (.terminate (.br ⟨.local 57, RegMap.args [(0, 55), (1, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 67), (8, 8), (9, 59), (10, 65), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b55 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 55)) 55⟩ { target := .local 55, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 181) (movR32M32LowEffect (π.pc code 181) 0 (.base 6 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 181) (ForAllInputs (DataLoadPre (π.pc code 181) (fun s => AddrMode.addr (.base 6 (.d8 0x18)) s ((π.pc code 181) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 181) 0 (.base 6 (.d8 0x18))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 182) (testR32R32Effect (π.pc code 182) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (testR32R32Effect (π.pc code 182) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 56, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 55, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 178) (movR64M64Effect (π.pc code 178) 6 (.sib 8 (some 2) 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 8, .gpr 2] []) (.reg (.gpr 6))) #v[8, 2]
    (.letOp (n := 56) (.exec (π.pc code 178) (ForAllInputs (DataLoadPre (π.pc code 178) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d8 0x50)) s ((π.pc code 178) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 178) 6 (.sib 8 (some 2) 3 (.d8 0x50))) (Reg.operands [.gpr 8, .gpr 2] [])) #v[8, 2]
    (.letOp (n := 57) (.out (π.pc code 179) (testR64R64Effect (π.pc code 179) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (testR64R64Effect (π.pc code 179) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 42, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 54, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 175) (movR64M64Effect (π.pc code 175) 6 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 175) (ForAllInputs (DataLoadPre (π.pc code 175) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 175) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 175) 6 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 176) (ForAllInputs (DataStorePre (π.pc code 176) (fun s => AddrMode.addr (.sib 8 (some 1) 3 .none) s ((π.pc code 176) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 176) 6 (.sib 8 (some 1) 3 .none)) (Reg.operands [.gpr 6, .gpr 8, .gpr 1] [])) #v[55, 8, 1]
    (.terminate (.br ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 168) (ForAllInputs (DataStorePre (π.pc code 168) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 168) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 168) 1 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 3] [])) #v[1, 3]
    (.letOp (n := 56) (.out (π.pc code 169) (movR64M64Effect (π.pc code 169) 1 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 57) (.exec (π.pc code 169) (ForAllInputs (DataLoadPre (π.pc code 169) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 169) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 169) 1 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 170) (ForAllInputs (DataStorePre (π.pc code 170) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 170) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 170) 1 (.base 3 .none)) (Reg.operands [.gpr 1, .gpr 3] [])) #v[56, 3]
    (.letOp (n := 59) (.exec (π.pc code 171) (ForAllInputs (DataStorePre (π.pc code 171) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 171) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 171) 3 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 3, .gpr 1] [])) #v[3, 56]
    (.letOp (n := 60) (.out (π.pc code 172) (movR64M64Effect (π.pc code 172) 1 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 172) (ForAllInputs (DataLoadPre (π.pc code 172) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 172) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 172) 1 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 173) (ForAllInputs (DataStorePre (π.pc code 173) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 173) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 173) 3 (.base 1 .none)) (Reg.operands [.gpr 3, .gpr 1] [])) #v[3, 60]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 161) (pxorXmmXmmEffect (π.pc code 161) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (pxorXmmXmmEffect (π.pc code 161) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.exec (π.pc code 162) (ForAllInputs (DataStorePre (π.pc code 162) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 162) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 162) (.base 3 (.d8 0x20)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 163) (ForAllInputs (DataStorePre (π.pc code 163) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 163) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 163) 3 1 (.base 3 .none)) (Reg.operands [.xmm 1, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.exec (π.pc code 164) (ForAllInputs (DataStorePre (π.pc code 164) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 164) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 164) 4 1 (.base 3 (.d8 0x10))) (Reg.operands [.xmm 1, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 60) (.out (π.pc code 165) (movR64M64Effect (π.pc code 165) 1 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 165) (ForAllInputs (DataLoadPre (π.pc code 165) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 165) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 165) 1 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 166) (testR64R64Effect (π.pc code 166) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[60, 60]
    (.letOp (n := 63) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (testR64R64Effect (π.pc code 166) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[60, 60]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 66, RegMap.args [(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 51, RegMap.args [(0, 0), (1, 60), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 158) (movR64M64Effect (π.pc code 158) 2 (.base 3 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 158) (ForAllInputs (DataLoadPre (π.pc code 158) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 158) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 158) 2 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 159) (movR64M64Effect (π.pc code 159) 0 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 159) (ForAllInputs (DataLoadPre (π.pc code 159) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 159) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 159) 0 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 160) (andR64Imm32Effect (π.pc code 160) 2 0xfffff000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (andR64Imm32Effect (π.pc code 160) 2 0xfffff000) (Reg.operands [.gpr 2] [])) #v[55]
    (.terminate (.br ⟨.local 50, RegMap.args [(0, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 155) (cdqeEffect (π.pc code 155) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (cdqeEffect (π.pc code 155) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 156) (leaR64Effect (π.pc code 156) 2 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (leaR64Effect (π.pc code 156) 2 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 157) (ForAllInputs (DataStorePre (π.pc code 157) (fun s => AddrMode.addr (.sib 2 (some 0) 0 (.d32 0x350)) s ((π.pc code 157) + BitVec.ofNat 64 7)) 1)) (movM8R8Effect (π.pc code 157) 7 1 (.sib 2 (some 0) 0 (.d32 0x350))) (Reg.operands [.gpr 1, .gpr 2, .gpr 0] [])) #v[1, 57, 55]
    (.terminate (.br ⟨.local 49, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 151) (subR32Imm8Effect (π.pc code 151) 3 0 0x7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (subR32Imm8Effect (π.pc code 151) 3 0 0x7) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 152) (ForAllInputs (DataStorePre (π.pc code 152) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 152) + BitVec.ofNat 64 6)) 1)) (movM8R8Effect (π.pc code 152) 6 1 (.rip (π.rel32 code 7))) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 58) (.out (π.pc code 153) (cmpR32Imm8Effect (π.pc code 153) 3 0 0x1f) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 59) (.out (π.pc code 153) (cmpR32Imm8Effect (π.pc code 153) 3 0 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (cmpR32Imm8Effect (π.pc code 153) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 7)) #v[58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 49, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 48, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 147) (movzxR32M8Effect (π.pc code 147) 7 2 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 147) (ForAllInputs (DataLoadPre (π.pc code 147) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 147) + BitVec.ofNat 64 7)) 1)) (movzxR32M8Effect (π.pc code 147) 7 2 (.rip (π.rel32 code 6))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 148) (leaR32Effect (π.pc code 148) 3 1 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (leaR32Effect (π.pc code 148) 3 1 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 149) (cmpR8Imm8Effect (π.pc code 149) 3 2 0xff) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (cmpR8Imm8Effect (π.pc code 149) 3 2 0xff) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 59, RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 47, RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 145) (cmpMImm32Effect (π.pc code 145) 8 64 (.base 3 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .CF) [.gpr 3] []) (.flag .CF)) #v[3]
    (.letOp (n := 56) (.out (π.pc code 145) (cmpMImm32Effect (π.pc code 145) 8 64 (.base 3 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 145) (ForAllInputs (DataLoadPre (π.pc code 145) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 145) + BitVec.ofNat 64 8)) 8)) (cmpMImm32Effect (π.pc code 145) 8 64 (.base 3 (.d8 0x20)) 0xfff) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 63, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 142) (leaR32Effect (π.pc code 142) 4 1 (.base 10 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 10] []) (.reg (.gpr 1))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (leaR32Effect (π.pc code 142) 4 1 (.base 10 (.d8 0x1))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 143) (movsxdR64R32Effect (π.pc code 143) 3 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (movsxdR64R32Effect (π.pc code 143) 3 1 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 144) (ForAllInputs (DataRmwPre (π.pc code 144) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d32 0x1d0)) s ((π.pc code 144) + BitVec.ofNat 64 8)) 8)) (subMREffect (π.pc code 144) 8 64 1 (.sib 8 (some 2) 3 (.d32 0x1d0))) (Reg.operands [.gpr 1, .gpr 8, .gpr 2] [])) #v[57, 8, 2]
    (.terminate (.br ⟨.local 45, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 138) (movzxR32M8Effect (π.pc code 138) 4 1 (.base 3 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 138) (ForAllInputs (DataLoadPre (π.pc code 138) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 138) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 138) 4 1 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 139) (movsxdR64R32Effect (π.pc code 139) 3 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (movsxdR64R32Effect (π.pc code 139) 3 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 140) (movR32R32Effect (π.pc code 140) 3 10 1) (EffectPart.reads (.reg (.gpr 10)) [.gpr 1] []) (.reg (.gpr 10))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (movR32R32Effect (π.pc code 140) 3 10 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 141) (andR32Imm8Effect (π.pc code 141) 4 10 0x1f) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (andR32Imm8Effect (π.pc code 141) 4 10 0x1f) (Reg.operands [.gpr 10] [])) #v[59]
    (.terminate (.br ⟨.local 44, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 133) (movzxR32M16Effect (π.pc code 133) 4 0 (.base 3 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 133) (ForAllInputs (DataLoadPre (π.pc code 133) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 133) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 133) 4 0 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 134) (shrR16Effect (π.pc code 134) 4 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (shrR16Effect (π.pc code 134) 4 0 6) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 135) (andR32Imm8Effect (π.pc code 135) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (andR32Imm8Effect (π.pc code 135) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 136) (cmpR32Imm8Effect (π.pc code 136) 3 0 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 136) (cmpR32Imm8Effect (π.pc code 136) 3 0 0x2f) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[59]
    (.letOp (n := 63) (.out (π.pc code 136) (cmpR32Imm8Effect (π.pc code 136) 3 0 0x2f) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (cmpR32Imm8Effect (π.pc code 136) 3 0 0x2f) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 65) (.pure (condOp 15)) #v[61, 62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 45, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 43, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 129) (pxorXmmXmmEffect (π.pc code 129) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (pxorXmmXmmEffect (π.pc code 129) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.exec (π.pc code 130) (ForAllInputs (DataStorePre (π.pc code 130) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 130) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 130) 3 1 (.base 3 .none)) (Reg.operands [.xmm 1, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 131) (cmpR64R64Effect (π.pc code 131) 3 0) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 0] []) (.flag .ZF)) #v[3, 0]
    (.letOp (n := 59) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (cmpR64R64Effect (π.pc code 131) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 53, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 42, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 122) (movR64M64Effect (π.pc code 122) 1 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 122) (ForAllInputs (DataLoadPre (π.pc code 122) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 122) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 122) 1 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 123) (ForAllInputs (DataStorePre (π.pc code 123) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 123) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 123) 9 (.base 1 (.d8 0x8))) (Reg.operands [.gpr 9, .gpr 1] [])) #v[9, 55]
    (.letOp (n := 58) (.out (π.pc code 124) (movR64M64Effect (π.pc code 124) 1 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 59) (.exec (π.pc code 124) (ForAllInputs (DataLoadPre (π.pc code 124) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 124) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 124) 1 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 125) (ForAllInputs (DataStorePre (π.pc code 125) (fun s => AddrMode.addr (.base 9 .none) s ((π.pc code 125) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 125) 1 (.base 9 .none)) (Reg.operands [.gpr 1, .gpr 9] [])) #v[58, 9]
    (.letOp (n := 61) (.out (π.pc code 126) (leaR64Effect (π.pc code 126) 1 (.base 2 (.d8 0xa))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (leaR64Effect (π.pc code 126) 1 (.base 2 (.d8 0xa))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 63) (.out (π.pc code 127) (cmpR64M64Effect (π.pc code 127) 3 (.sib 8 (some 2) 3 (.d8 0x50))) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 8, .gpr 2] []) (.flag .ZF)) #v[3, 8, 2]
    (.letOp (n := 64) (.exec (π.pc code 127) (ForAllInputs (DataLoadPre (π.pc code 127) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d8 0x50)) s ((π.pc code 127) + BitVec.ofNat 64 5)) 8)) (cmpR64M64Effect (π.pc code 127) 3 (.sib 8 (some 2) 3 (.d8 0x50))) (Reg.operands [.gpr 3, .gpr 8, .gpr 2] [])) #v[3, 8, 2]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 52, RegMap.args [(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 41, RegMap.args [(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 118) (leaR64Effect (π.pc code 118) 8 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (leaR64Effect (π.pc code 118) 8 (.rip (π.rel32 code 5))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 119) (movR64M64Effect (π.pc code 119) 0 (.sib 8 (some 2) 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 2] []) (.reg (.gpr 0))) #v[55, 2]
    (.letOp (n := 58) (.exec (π.pc code 119) (ForAllInputs (DataLoadPre (π.pc code 119) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d8 0x50)) s ((π.pc code 119) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 119) 0 (.sib 8 (some 2) 3 (.d8 0x50))) (Reg.operands [.gpr 8, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 59) (.out (π.pc code 120) (cmpR64R64Effect (π.pc code 120) 3 9) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 9] []) (.flag .ZF)) #v[3, 9]
    (.letOp (n := 60) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (cmpR64R64Effect (π.pc code 120) 3 9) (Reg.operands [.gpr 3, .gpr 9] [])) #v[3, 9]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 28, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 40, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b38 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 38)) 55⟩ { target := .local 38, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 115) (testR64R64Effect (π.pc code 115) 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[9, 9]
    (.letOp (n := 56) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (testR64R64Effect (π.pc code 115) 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[9, 9]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b36 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 20, RegMap.args (entryMap (live 36)) 55⟩)

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (movsxdR64R32Effect (π.pc code 111) 3 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (movsxdR64R32Effect (π.pc code 111) 3 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 112) (testR64R64Effect (π.pc code 112) 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[9, 9]
    (.letOp (n := 58) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (testR64R64Effect (π.pc code 112) 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[9, 9]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 36, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b34 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 12, RegMap.args (entryMap (live 34)) 55⟩)

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (cmpMREffect (π.pc code 108) 5 64 9 (.sib 8 (some 2) 3 (.d8 0x50))) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 8, .gpr 2] []) (.flag .ZF)) #v[9, 8, 2]
    (.letOp (n := 56) (.exec (π.pc code 108) (ForAllInputs (DataLoadPre (π.pc code 108) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d8 0x50)) s ((π.pc code 108) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 108) 5 64 9 (.sib 8 (some 2) 3 (.d8 0x50))) (Reg.operands [.gpr 9, .gpr 8, .gpr 2] [])) #v[9, 8, 2]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 34, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (testR32R32Effect (π.pc code 106) 2 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[7, 7]
    (.letOp (n := 56) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (testR32R32Effect (π.pc code 106) 2 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 12, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 33, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 104) (cmpR32Imm8Effect (π.pc code 104) 3 1 0x13) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.out (π.pc code 104) (cmpR32Imm8Effect (π.pc code 104) 3 1 0x13) (EffectPart.reads (.flag .SF) [.gpr 1] []) (.flag .SF)) #v[1]
    (.letOp (n := 57) (.out (π.pc code 104) (cmpR32Imm8Effect (π.pc code 104) 3 1 0x13) (EffectPart.reads (.flag .OF) [.gpr 1] []) (.flag .OF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (cmpR32Imm8Effect (π.pc code 104) 3 1 0x13) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 27, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 32, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 99) (leaR32Effect (π.pc code 99) 4 1 (.base 10 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 10] []) (.reg (.gpr 1))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (leaR32Effect (π.pc code 99) 4 1 (.base 10 (.d8 0x1))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 100) (movsxdR64R32Effect (π.pc code 100) 3 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movsxdR64R32Effect (π.pc code 100) 3 0 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 101) (leaR64Effect (π.pc code 101) 0 (.sib 0 (some 0) 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[57, 57]
    (.letOp (n := 60) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (leaR64Effect (π.pc code 101) 0 (.sib 0 (some 0) 3 .none)) (Reg.operands [.gpr 0, .gpr 0] [])) #v[57, 57]
    (.letOp (n := 61) (.out (π.pc code 102) (cmpMREffect (π.pc code 102) 8 64 0 (.sib 8 (some 2) 3 (.d32 0x1d0))) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 8, .gpr 2] []) (.flag .CF)) #v[59, 8, 2]
    (.letOp (n := 62) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d32 0x1d0)) s ((π.pc code 102) + BitVec.ofNat 64 8)) 8)) (cmpMREffect (π.pc code 102) 8 64 0 (.sib 8 (some 2) 3 (.d32 0x1d0))) (Reg.operands [.gpr 0, .gpr 8, .gpr 2] [])) #v[59, 8, 2]
    (.letOp (n := 63) (.pure (condOp 2)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 32, RegMap.args [(0, 59), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 31, RegMap.args [(0, 59), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (cdqeEffect (π.pc code 96) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (cdqeEffect (π.pc code 96) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 97) (cmpM8Imm8Effect (π.pc code 97) 9 (.sib 8 (some 0) 0 (.d32 0x370)) 0x63) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 0] []) (.flag .CF)) #v[8, 55]
    (.letOp (n := 58) (.out (π.pc code 97) (cmpM8Imm8Effect (π.pc code 97) 9 (.sib 8 (some 0) 0 (.d32 0x370)) 0x63) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 0] []) (.flag .ZF)) #v[8, 55]
    (.letOp (n := 59) (.exec (π.pc code 97) (ForAllInputs (DataLoadPre (π.pc code 97) (fun s => AddrMode.addr (.sib 8 (some 0) 0 (.d32 0x370)) s ((π.pc code 97) + BitVec.ofNat 64 9)) 1)) (cmpM8Imm8Effect (π.pc code 97) 9 (.sib 8 (some 0) 0 (.d32 0x370)) 0x63) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 27, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 30, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 94) (ForAllInputs (DataStorePre (π.pc code 94) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d8 0x50)) s ((π.pc code 94) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 94) (.sib 8 (some 2) 3 (.d8 0x50)) 0x0) (Reg.operands [.gpr 8, .gpr 2] [])) #v[8, 2]
    (.terminate (.br ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (movR64M64Effect (π.pc code 93) 0 (.sib 8 (some 2) 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 2] []) (.reg (.gpr 0))) #v[8, 2]
    (.letOp (n := 56) (.exec (π.pc code 93) (ForAllInputs (DataLoadPre (π.pc code 93) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d8 0x50)) s ((π.pc code 93) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 93) 0 (.sib 8 (some 2) 3 (.d8 0x50))) (Reg.operands [.gpr 8, .gpr 2] [])) #v[8, 2]
    (.terminate (.br ⟨.local 28, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (subR32Imm8Effect (π.pc code 89) 3 0 0x7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (subR32Imm8Effect (π.pc code 89) 3 0 0x7) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 90) (leaR64Effect (π.pc code 90) 8 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (leaR64Effect (π.pc code 90) 8 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 91) (cmpR32Imm8Effect (π.pc code 91) 3 0 0x1f) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 60) (.out (π.pc code 91) (cmpR32Imm8Effect (π.pc code 91) 3 0 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (cmpR32Imm8Effect (π.pc code 91) 3 0 0x1f) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 29, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 27, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 87) (movR64M64Effect (π.pc code 87) 0 (.sib 8 (some 2) 3 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 2] []) (.reg (.gpr 0))) #v[8, 2]
    (.letOp (n := 56) (.exec (π.pc code 87) (ForAllInputs (DataLoadPre (π.pc code 87) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d8 0x50)) s ((π.pc code 87) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 87) 0 (.sib 8 (some 2) 3 (.d8 0x50))) (Reg.operands [.gpr 8, .gpr 2] [])) #v[8, 2]
    (.terminate (.br ⟨.local 40, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (leaR64Effect (π.pc code 84) 8 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (leaR64Effect (π.pc code 84) 8 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 85) (testR64R64Effect (π.pc code 85) 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[9, 9]
    (.letOp (n := 58) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (testR64R64Effect (π.pc code 85) 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[9, 9]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 44, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 25, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (cmpR64R64Effect (π.pc code 82) 3 9) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 9] []) (.flag .ZF)) #v[3, 9]
    (.letOp (n := 56) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (cmpR64R64Effect (π.pc code 82) 3 9) (Reg.operands [.gpr 3, .gpr 9] [])) #v[3, 9]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (movsxdR64R32Effect (π.pc code 81) 3 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movsxdR64R32Effect (π.pc code 81) 3 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (cmpR64Imm32Effect (π.pc code 79) 2 0xfff) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 56) (.out (π.pc code 79) (cmpR64Imm32Effect (π.pc code 79) 2 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (cmpR64Imm32Effect (π.pc code 79) 2 0xfff) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (leaR64Effect (π.pc code 77) 8 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (leaR64Effect (π.pc code 77) 8 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 44, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (testR64R64Effect (π.pc code 75) 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[9, 9]
    (.letOp (n := 56) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (testR64R64Effect (π.pc code 75) 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[9, 9]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (andR64Imm32Effect (π.pc code 66) 2 0xfffff000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (andR64Imm32Effect (π.pc code 66) 2 0xfffff000) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 67) (leaR64Effect (π.pc code 67) 8 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (leaR64Effect (π.pc code 67) 8 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 68) (leaR64Effect (π.pc code 68) 1 (.base 2 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (leaR64Effect (π.pc code 68) 1 (.base 2 (.d8 0xf0))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 69) (movsxdR64R32Effect (π.pc code 69) 3 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (movsxdR64R32Effect (π.pc code 69) 3 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 70) (movzxR32M16Effect (π.pc code 70) 5 8 (.sib 8 (some 2) 1 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 2] []) (.reg (.gpr 8))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 70) (ForAllInputs (DataLoadPre (π.pc code 70) (fun s => AddrMode.addr (.sib 8 (some 2) 1 .none) s ((π.pc code 70) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 70) 5 8 (.sib 8 (some 2) 1 .none)) (Reg.operands [.gpr 8, .gpr 2] [])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 71) (shlR32Effect (π.pc code 71) 4 8 4) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (shlR32Effect (π.pc code 71) 4 8 4) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 72) (movsxdR64R32Effect (π.pc code 72) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movsxdR64R32Effect (π.pc code 72) 3 8 8) (Reg.operands [.gpr 8] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 73) (cmpR64R64Effect (π.pc code 73) 1 8) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 8] []) (.flag .CF)) #v[59, 67]
    (.letOp (n := 70) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (cmpR64R64Effect (π.pc code 73) 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[59, 67]
    (.letOp (n := 71) (.pure (condOp 3)) #v[69]
    (.terminate (.condBr (Fin.last 71) ⟨.local 23, RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 67), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 67), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (cmpR64Imm32Effect (π.pc code 64) 2 0xfff) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[2]
    (.letOp (n := 56) (.out (π.pc code 64) (cmpR64Imm32Effect (π.pc code 64) 2 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (cmpR64Imm32Effect (π.pc code 64) 2 0xfff) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (movR64M64Effect (π.pc code 61) 2 (.base 3 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 61) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 61) 2 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 62) (testR8R8Effect (π.pc code 62) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 58) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (testR8R8Effect (π.pc code 62) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 58) (movR64M64Effect (π.pc code 58) 9 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 3] []) (.reg (.gpr 9))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 58) (ForAllInputs (DataLoadPre (π.pc code 58) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 58) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 58) 9 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 59) (cmpR32Imm8Effect (π.pc code 59) 3 0 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.out (π.pc code 59) (cmpR32Imm8Effect (π.pc code 59) 3 0 0x2f) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[0]
    (.letOp (n := 59) (.out (π.pc code 59) (cmpR32Imm8Effect (π.pc code 59) 3 0 0x2f) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (cmpR32Imm8Effect (π.pc code 59) 3 0 0x2f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 56) (andR32Imm8Effect (π.pc code 56) 4 8 0x20) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.out (π.pc code 56) (andR32Imm8Effect (π.pc code 56) 4 8 0x20) (EffectPart.reads (.flag .ZF) [.gpr 8] []) (.flag .ZF)) #v[8]
    (.letOp (n := 57) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (andR32Imm8Effect (π.pc code 56) 4 8 0x20) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (addR64Imm8Effect (π.pc code 53) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (addR64Imm8Effect (π.pc code 53) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 54) (popR64Effect (π.pc code 54) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 54) (popR64Effect (π.pc code 54) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 54) (ForAllInputs (DataPopPre (π.pc code 54))) (popR64Effect (π.pc code 54) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 55) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[58]
    (.letOp (n := 61) (.out (π.pc code 55) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 55) (ForAllInputs (DataRetPre (π.pc code 55))) (retEffect) (Reg.operands [.gpr 4] [])) #v[58]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 50) (ForAllInputs (DataLockedRmwPre (π.pc code 50) (fun s => AddrMode.addr (.base 3 (.d8 0x1c)) s ((π.pc code 50) + BitVec.ofNat 64 4)) 4)) (orMREffect (π.pc code 50) 4 32 6 (.base 3 (.d8 0x1c))) (Reg.operands [.gpr 6, .gpr 3] [])) #v[6, 3]
    (.letOp (n := 56) (.out (π.pc code 51) (xorR32R32Effect (π.pc code 51) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 57) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (xorR32R32Effect (π.pc code 51) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 52) (xorR32R32Effect (π.pc code 52) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (xorR32R32Effect (π.pc code 52) 2 2 2) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 56), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 44) (ForAllInputs (DataStorePre (π.pc code 44) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 44) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 44) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 56) (.out (π.pc code 45) (movR64M64Effect (π.pc code 45) 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 45) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 45) 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 46) (ForAllInputs (DataStorePre (π.pc code 46) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 46) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 46) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[56, 3]
    (.letOp (n := 59) (.exec (π.pc code 47) (ForAllInputs (DataStorePre (π.pc code 47) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 47) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 47) 3 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 56]
    (.letOp (n := 60) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 48) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 49) (ForAllInputs (DataStorePre (π.pc code 49) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 49) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 49) 3 (.base 0 .none)) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 60]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 60), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (addR64Imm8Effect (π.pc code 40) 2 0xa) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (addR64Imm8Effect (π.pc code 40) 2 0xa) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 41) (movR64M64Effect (π.pc code 41) 0 (.sib 8 (some 2) 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 2] []) (.reg (.gpr 0))) #v[8, 55]
    (.letOp (n := 58) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.sib 8 (some 2) 3 .none) s ((π.pc code 41) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 41) 0 (.sib 8 (some 2) 3 .none)) (Reg.operands [.gpr 8, .gpr 2] [])) #v[8, 55]
    (.letOp (n := 59) (.out (π.pc code 42) (testR64R64Effect (π.pc code 42) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 60) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (testR64R64Effect (π.pc code 42) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[57, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 67, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 11, RegMap.args [(0, 57), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b9 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 9)) 55⟩ { target := .local 9, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (cmpMImm8Effect (π.pc code 37) 4 64 (.base 3 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 37) + BitVec.ofNat 64 4)) 8)) (cmpMImm8Effect (π.pc code 37) 4 64 (.base 3 .none) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 10, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 7)) 55⟩ { target := .local 7, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (cmpMImm8Effect (π.pc code 34) 5 64 (.base 3 (.d8 0x8)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 34) (ForAllInputs (DataLoadPre (π.pc code 34) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 34) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 34) 5 64 (.base 3 (.d8 0x8)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 8, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 7, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (leaR64Effect (π.pc code 30) 8 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (leaR64Effect (π.pc code 30) 8 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 31) (movsxdR64R32Effect (π.pc code 31) 3 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movsxdR64R32Effect (π.pc code 31) 3 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 32) (cmpMREffect (π.pc code 32) 5 64 3 (.sib 8 (some 2) 3 (.d8 0x50))) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 8, .gpr 2] []) (.flag .ZF)) #v[3, 55, 57]
    (.letOp (n := 60) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.sib 8 (some 2) 3 (.d8 0x50)) s ((π.pc code 32) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 32) 5 64 3 (.sib 8 (some 2) 3 (.d8 0x50))) (Reg.operands [.gpr 3, .gpr 8, .gpr 2] [])) #v[3, 55, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b4 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 4)) 55⟩ { target := .local 4, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (cmpR32Imm8Effect (π.pc code 27) 3 0 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 27) (cmpR32Imm8Effect (π.pc code 27) 3 0 0x2f) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[0]
    (.letOp (n := 57) (.out (π.pc code 27) (cmpR32Imm8Effect (π.pc code 27) 3 0 0x2f) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (cmpR32Imm8Effect (π.pc code 27) 3 0 0x2f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (testR32R32Effect (π.pc code 25) 2 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[7, 7]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (testR32R32Effect (π.pc code 25) 2 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (shrR16Effect (π.pc code 13) 4 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (shrR16Effect (π.pc code 13) 4 0 6) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 14) (movR32R32Effect (π.pc code 14) 3 10 8) (EffectPart.reads (.reg (.gpr 10)) [.gpr 8] []) (.reg (.gpr 10))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR32R32Effect (π.pc code 14) 3 10 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 59) (.out (π.pc code 15) (orR32R32Effect (π.pc code 15) 2 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 2] []) (.reg (.gpr 7))) #v[7, 2]
    (.letOp (n := 60) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (orR32R32Effect (π.pc code 15) 2 7 2) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 2]
    (.letOp (n := 61) (.out (π.pc code 16) (andR32Imm8Effect (π.pc code 16) 3 1 0x1f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 62) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (andR32Imm8Effect (π.pc code 16) 3 1 0x1f) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 63) (.out (π.pc code 17) (movR32Imm32Effect (π.pc code 17) 5 2 0x2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR32Imm32Effect (π.pc code 17) 5 2 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 18) (andR32Imm8Effect (π.pc code 18) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (andR32Imm8Effect (π.pc code 18) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 67) (.out (π.pc code 19) (shlR32ClEffect (π.pc code 19) 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[63, 61]
    (.letOp (n := 68) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (shlR32ClEffect (π.pc code 19) 2 2) (Reg.operands [.gpr 2, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63, 61]
    (.letOp (n := 69) (.out (π.pc code 20) (leaR32Effect (π.pc code 20) 4 9 (.sib 6 (some 7) 0 .none)) (EffectPart.reads (.reg (.gpr 9)) [.gpr 6, .gpr 7] []) (.reg (.gpr 9))) #v[6, 59]
    (.letOp (n := 70) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR32Effect (π.pc code 20) 4 9 (.sib 6 (some 7) 0 .none)) (Reg.operands [.gpr 6, .gpr 7] [])) #v[6, 59]
    (.letOp (n := 71) (.out (π.pc code 21) (andR32Imm8Effect (π.pc code 21) 4 10 0x1f) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[57]
    (.letOp (n := 72) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (andR32Imm8Effect (π.pc code 21) 4 10 0x1f) (Reg.operands [.gpr 10] [])) #v[57]
    (.letOp (n := 73) (.out (π.pc code 22) (subR32Imm8Effect (π.pc code 22) 3 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[67]
    (.letOp (n := 74) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (subR32Imm8Effect (π.pc code 22) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[67]
    (.letOp (n := 75) (.out (π.pc code 23) (cmpR32R32Effect (π.pc code 23) 3 9 2) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 2] []) (.flag .ZF)) #v[69, 73]
    (.letOp (n := 76) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (cmpR32R32Effect (π.pc code 23) 3 9 2) (Reg.operands [.gpr 9, .gpr 2] [])) #v[69, 73]
    (.letOp (n := 77) (.pure (condOp 4)) #v[75]
    (.terminate (.condBr (Fin.last 77) ⟨.local 14, RegMap.args [(0, 65), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 69), (10, 71), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ ⟨.local 2, RegMap.args [(0, 65), (1, 61), (2, 73), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 69), (10, 71), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 75), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (movR32R32Effect (π.pc code 2) 2 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR32R32Effect (π.pc code 2) 2 1 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 3) (movqXmmR64Effect (π.pc code 3) 5 0 7) (EffectPart.reads (.reg (.xmm 0)) [.gpr 7] []) (.reg (.xmm 0))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movqXmmR64Effect (π.pc code 3) 5 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 4) (movR32Imm32Effect (π.pc code 4) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR32Imm32Effect (π.pc code 4) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (punpcklqdqXmmXmmEffect (π.pc code 5) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[61, 61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (punpcklqdqXmmXmmEffect (π.pc code 5) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[61, 61]
    (.letOp (n := 67) (.out (π.pc code 6) (shlR32ClEffect (π.pc code 6) 2 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[63, 59]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (shlR32ClEffect (π.pc code 6) 2 6) (Reg.operands [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63, 59]
    (.letOp (n := 69) (.out (π.pc code 7) (subR64Imm8Effect (π.pc code 7) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm8Effect (π.pc code 7) 4 0x10) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 71) (.out (π.pc code 8) (movzxR32M8Effect (π.pc code 8) 5 8 (.base 3 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 3] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 8) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 8) 5 8 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 73) (.out (π.pc code 9) (movzxR32M16Effect (π.pc code 9) 4 0 (.base 7 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 9) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 9) 4 0 (.base 7 (.d8 0x20))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 75) (.out (π.pc code 10) (movR32M32LowEffect (π.pc code 10) 7 (.base 7 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 76) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 7 (.d8 0x1c)) s ((π.pc code 10) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 10) 7 (.base 7 (.d8 0x1c))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 77) (.out (π.pc code 11) (movR32M32LowEffect (π.pc code 11) 2 (.base 3 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 78) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s ((π.pc code 11) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 11) 2 (.base 3 (.d8 0x18))) (Reg.operands [.gpr 3] [])) #v[57]
    (.letOp (n := 79) (.out (π.pc code 12) (movR32R32Effect (π.pc code 12) 3 1 8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8] []) (.reg (.gpr 1))) #v[71]
    (.letOp (n := 80) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32R32Effect (π.pc code 12) 3 1 8) (Reg.operands [.gpr 8] [])) #v[71]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 73), (1, 79), (2, 77), (3, 57), (4, 69), (5, 5), (6, 67), (7, 75), (8, 71), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 65), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩)))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) (.node
    (b63 π) .nil .nil) .nil) (.node (b47 π) .nil .nil)) (.node (b23 π) (.node (b39 π) .nil .nil)
    (.node (b55 π) .nil .nil))) (.node (b11 π) (.node (b19 π) (.node (b35 π) (.node
    (b67 π) .nil .nil) .nil) (.node (b51 π) .nil .nil)) (.node (b27 π) (.node (b43 π) .nil .nil)
    (.node (b59 π) .nil .nil)))) (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node (b33 π) (.node
    (b65 π) .nil .nil) .nil) (.node (b49 π) .nil .nil)) (.node (b25 π) (.node (b41 π) .nil .nil)
    (.node (b57 π) .nil .nil))) (.node (b13 π) (.node (b21 π) (.node (b37 π) .nil .nil) (.node
    (b53 π) .nil .nil)) (.node (b29 π) (.node (b45 π) .nil .nil) (.node (b61 π) .nil .nil)))))
    (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) (.node
    (b64 π) .nil .nil) .nil) (.node (b48 π) .nil .nil)) (.node (b24 π) (.node (b40 π) .nil .nil)
    (.node (b56 π) .nil .nil))) (.node (b12 π) (.node (b20 π) (.node (b36 π) .nil .nil) (.node
    (b52 π) .nil .nil)) (.node (b28 π) (.node (b44 π) .nil .nil) (.node (b60 π) .nil .nil))))
    (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node (b34 π) (.node (b66 π) .nil .nil) .nil)
    (.node (b50 π) .nil .nil)) (.node (b26 π) (.node (b42 π) .nil .nil) (.node
    (b58 π) .nil .nil))) (.node (b14 π) (.node (b22 π) (.node (b38 π) .nil .nil) (.node
    (b54 π) .nil .nil)) (.node (b30 π) (.node (b46 π) .nil .nil) (.node (b62 π) .nil .nil))))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"nontrivial_free", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4064a0 : Nat := 0
noncomputable abbrev block_0x4064cc : Nat := 1
noncomputable abbrev block_0x4064f2 : Nat := 2
noncomputable abbrev block_0x4064f6 : Nat := 3
noncomputable abbrev block_0x4064fb : Nat := 4
noncomputable abbrev block_0x4064fc : Nat := 5
noncomputable abbrev block_0x40650d : Nat := 6
noncomputable abbrev block_0x406514 : Nat := 7
noncomputable abbrev block_0x406515 : Nat := 8
noncomputable abbrev block_0x40651b : Nat := 9
noncomputable abbrev block_0x40651c : Nat := 10
noncomputable abbrev block_0x40652d : Nat := 11
noncomputable abbrev block_0x406542 : Nat := 12
noncomputable abbrev block_0x40654a : Nat := 13
noncomputable abbrev block_0x406550 : Nat := 14
noncomputable abbrev block_0x406556 : Nat := 15
noncomputable abbrev block_0x406563 : Nat := 16
noncomputable abbrev block_0x40656b : Nat := 17
noncomputable abbrev block_0x406578 : Nat := 18
noncomputable abbrev block_0x40659e : Nat := 19
noncomputable abbrev block_0x4065a7 : Nat := 20
noncomputable abbrev block_0x4065b3 : Nat := 21
noncomputable abbrev block_0x4065c0 : Nat := 22
noncomputable abbrev block_0x4065c3 : Nat := 23
noncomputable abbrev block_0x4065c8 : Nat := 24
noncomputable abbrev block_0x4065d8 : Nat := 25
noncomputable abbrev block_0x4065e2 : Nat := 26
noncomputable abbrev block_0x4065f1 : Nat := 27
noncomputable abbrev block_0x4065f6 : Nat := 28
noncomputable abbrev block_0x406604 : Nat := 29
noncomputable abbrev block_0x406611 : Nat := 30
noncomputable abbrev block_0x406626 : Nat := 31
noncomputable abbrev block_0x40662b : Nat := 32
noncomputable abbrev block_0x406633 : Nat := 33
noncomputable abbrev block_0x40663e : Nat := 34
noncomputable abbrev block_0x406643 : Nat := 35
noncomputable abbrev block_0x40664b : Nat := 36
noncomputable abbrev block_0x406650 : Nat := 37
noncomputable abbrev block_0x406655 : Nat := 38
noncomputable abbrev block_0x40665d : Nat := 39
noncomputable abbrev block_0x40666e : Nat := 40
noncomputable abbrev block_0x40668a : Nat := 41
noncomputable abbrev block_0x40669a : Nat := 42
noncomputable abbrev block_0x4066aa : Nat := 43
noncomputable abbrev block_0x4066b8 : Nat := 44
noncomputable abbrev block_0x4066c7 : Nat := 45
noncomputable abbrev block_0x4066d5 : Nat := 46
noncomputable abbrev block_0x4066e8 : Nat := 47
noncomputable abbrev block_0x4066f6 : Nat := 48
noncomputable abbrev block_0x406706 : Nat := 49
noncomputable abbrev block_0x406715 : Nat := 50
noncomputable abbrev block_0x406738 : Nat := 51
noncomputable abbrev block_0x406752 : Nat := 52
noncomputable abbrev block_0x40675f : Nat := 53
noncomputable abbrev block_0x40676d : Nat := 54
noncomputable abbrev block_0x406774 : Nat := 55
noncomputable abbrev block_0x406775 : Nat := 56
noncomputable abbrev block_0x40678e : Nat := 57
noncomputable abbrev block_0x4067a0 : Nat := 58
noncomputable abbrev block_0x4067ac : Nat := 59
noncomputable abbrev block_0x4067c0 : Nat := 60
noncomputable abbrev block_0x4067cb : Nat := 61
noncomputable abbrev block_0x4067d0 : Nat := 62
noncomputable abbrev block_0x4067da : Nat := 63
noncomputable abbrev block_0x4067ea : Nat := 64
noncomputable abbrev block_0x406805 : Nat := 65
noncomputable abbrev block_0x40680f : Nat := 66
noncomputable abbrev block_0x40681e : Nat := 67

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 68 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 68 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.nontrivial_free
