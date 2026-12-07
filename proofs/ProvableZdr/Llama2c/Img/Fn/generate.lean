/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Divsd
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Maxss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomiss
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.generate

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0xB8, 0x0F, 0x30, 0x41, 0x00, 0x41, 0x56, 0x41, 0x55, 0x49, 0x89, 0xF5, 0x41, 0x54,
    0x55, 0x44, 0x89, 0xC5, 0x53, 0x48, 0x89, 0xCB, 0x48, 0x83, 0xEC, 0x58, 0x48, 0x85, 0xC9, 0x48,
    0x0F, 0x44, 0xD8, 0x48, 0x89, 0x7C, 0x24, 0x08, 0x48, 0x89, 0x54, 0x24, 0x28, 0x48, 0x89, 0xDF,
    0xC7, 0x44, 0x24, 0x3C, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x3C,
    0x85, 0x0C, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x4C, 0x24, 0x3C, 0x31,
    0xC9, 0x48, 0x89, 0xDE, 0x49, 0x89, 0xC0, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xEF, 0x48,
    0x89, 0x44, 0x24, 0x20, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x44, 0x24, 0x3C, 0x85, 0xC0, 0x0F,
    0x8E, 0xCC, 0x02, 0x00, 0x00, 0x48, 0x8B, 0x4C, 0x24, 0x20, 0x44, 0x8B, 0x31, 0x85, 0xED, 0x0F,
    0x8E, 0xAD, 0x02, 0x00, 0x00, 0x83, 0xE8, 0x01, 0x48, 0xC7, 0x04, 0x24, 0x00, 0x00, 0x00, 0x00,
    0x31, 0xDB, 0x89, 0x44, 0x24, 0x14, 0x48, 0x63, 0xC5, 0x48, 0x89, 0x44, 0x24, 0x18, 0xE9, 0xB0,
    0x00, 0x00, 0x00, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x20, 0x44, 0x8B, 0x7C,
    0x98, 0x04, 0x41, 0x83, 0xFF, 0x01, 0x0F, 0x84, 0x24, 0x01, 0x00, 0x00, 0x49, 0x63, 0xC7, 0x48,
    0xC1, 0xE0, 0x03, 0x49, 0x8B, 0x55, 0x00, 0x4C, 0x8B, 0x24, 0x02, 0x41, 0x83, 0xFE, 0x01, 0x0F,
    0x84, 0xA3, 0x01, 0x00, 0x00, 0x31, 0xC0, 0x48, 0x8D, 0x54, 0x24, 0x40, 0xBE, 0x77, 0x30, 0x41,
    0x00, 0x4C, 0x89, 0xE7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x83, 0xF8, 0x01, 0x0F, 0x84, 0xAE, 0x01,
    0x00, 0x00, 0x4D, 0x85, 0xE4, 0x74, 0x30, 0x41, 0x0F, 0xB6, 0x04, 0x24, 0x84, 0xC0, 0x74, 0x27,
    0x41, 0x80, 0x7C, 0x24, 0x01, 0x00, 0x75, 0x10, 0x8D, 0x50, 0xE0, 0x83, 0xFA, 0x5E, 0x76, 0x08,
    0x83, 0xE8, 0x09, 0x83, 0xF8, 0x04, 0x77, 0x0F, 0x4C, 0x89, 0xE6, 0xBF, 0x9D, 0x30, 0x41, 0x00,
    0x31, 0xC0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x83, 0x3C, 0x24, 0x00, 0x0F, 0x84, 0x7A, 0x01, 0x00, 0x00, 0x48, 0x8D,
    0x43, 0x01, 0x48, 0x39, 0x44, 0x24, 0x18, 0x0F, 0x84, 0x93, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC3,
    0x45, 0x89, 0xFE, 0x48, 0x8B, 0x7C, 0x24, 0x08, 0x44, 0x89, 0xF6, 0x89, 0xDA, 0x89, 0xDD, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC6, 0x39, 0x5C, 0x24, 0x14, 0x0F, 0x8F, 0x37, 0xFF, 0xFF,
    0xFF, 0x48, 0x8B, 0x44, 0x24, 0x28, 0x66, 0x0F, 0xEF, 0xD2, 0x0F, 0x2E, 0x50, 0x10, 0x0F, 0x8A,
    0x8C, 0x01, 0x00, 0x00, 0x0F, 0x85, 0x86, 0x01, 0x00, 0x00, 0x8B, 0x00, 0xF3, 0x0F, 0x10, 0x06,
    0x83, 0xF8, 0x01, 0x0F, 0x8E, 0x8F, 0x01, 0x00, 0x00, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31,
    0xFF, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x40, 0x00,
    0xF3, 0x0F, 0x10, 0x0C, 0x96, 0x0F, 0x2F, 0xC8, 0xF3, 0x0F, 0x5F, 0xC8, 0x44, 0x0F, 0x47, 0xFA,
    0x48, 0x83, 0xC2, 0x01, 0x0F, 0x28, 0xC1, 0x48, 0x39, 0xD0, 0x75, 0xE4, 0x41, 0x83, 0xFF, 0x01,
    0x0F, 0x85, 0xE6, 0xFE, 0xFF, 0xFF, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xBF, 0x0A, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xDB, 0x74, 0x6F, 0x48, 0x8D,
    0x74, 0x24, 0x40, 0x31, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x74, 0x24, 0x48, 0x66,
    0x0F, 0xEF, 0xC0, 0x48, 0xB8, 0xDB, 0x34, 0xB6, 0xD7, 0x82, 0xDE, 0x1B, 0x43, 0x66, 0x0F, 0xEF,
    0xC9, 0xF2, 0x0F, 0x2A, 0xC5, 0x48, 0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x48, 0xF7, 0xEE, 0x48,
    0xC1, 0xFE, 0x3F, 0x48, 0x8B, 0x04, 0x24, 0x48, 0x69, 0x4C, 0x24, 0x40, 0xE8, 0x03, 0x00, 0x00,
    0x48, 0xC1, 0xFA, 0x12, 0x48, 0x29, 0xF2, 0xBE, 0xA0, 0x30, 0x41, 0x00, 0x48, 0x01, 0xD1, 0x48,
    0x29, 0xC1, 0xB8, 0x01, 0x00, 0x00, 0x00, 0xF2, 0x48, 0x0F, 0x2A, 0xC9, 0xF2, 0x0F, 0x5E, 0xC1,
    0xF2, 0x0F, 0x59, 0x05, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7C,
    0x24, 0x20, 0x48, 0x83, 0xC4, 0x58, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F,
    0xE9, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x00, 0x41, 0x80, 0x3C, 0x24, 0x20, 0x75, 0x04, 0x49,
    0x83, 0xC4, 0x01, 0x31, 0xC0, 0x48, 0x8D, 0x54, 0x24, 0x40, 0xBE, 0x77, 0x30, 0x41, 0x00, 0x4C,
    0x89, 0xE7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x83, 0xF8, 0x01, 0x0F, 0x85, 0x57, 0xFE, 0xFF, 0xFF,
    0x0F, 0xB6, 0x44, 0x24, 0x40, 0x01, 0xC0, 0x48, 0x98, 0x4D, 0x8D, 0x64, 0x05, 0x20, 0xE9, 0x44,
    0xFE, 0xFF, 0xFF, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0x48, 0x8D, 0x74, 0x24, 0x40, 0x31, 0xFF, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x74, 0x24, 0x48, 0x48, 0xB8, 0xDB, 0x34, 0xB6, 0xD7, 0x82,
    0xDE, 0x1B, 0x43, 0x4C, 0x69, 0x64, 0x24, 0x40, 0xE8, 0x03, 0x00, 0x00, 0x48, 0xF7, 0xEE, 0x48,
    0xC1, 0xFE, 0x3F, 0x48, 0xC1, 0xFA, 0x12, 0x48, 0x29, 0xF2, 0x49, 0x8D, 0x04, 0x14, 0x48, 0x89,
    0x04, 0x24, 0x48, 0x8D, 0x43, 0x01, 0x48, 0x39, 0x44, 0x24, 0x18, 0x0F, 0x85, 0x4C, 0xFE, 0xFF,
    0xFF, 0xE9, 0xDA, 0xFE, 0xFF, 0xFF, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x7C, 0x24, 0x28, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0xC7, 0xE9, 0x90, 0xFD,
    0xFF, 0xFF, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0x31, 0xC0, 0x45, 0x31, 0xFF, 0xE9, 0x91, 0xFD,
    0xFF, 0xFF, 0xBF, 0x0A, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x1C, 0xFF, 0xFF,
    0xFF, 0xBF, 0xA0, 0x31, 0x41, 0x00, 0xBA, 0x35, 0x00, 0x00, 0x00, 0xBE, 0x01, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF, 0x01, 0x00, 0x00,
    0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 2), (0x2, 5), (0x7, 2), (0x9, 2), (0xb, 3), (0xe, 2), (0x10, 1), (0x11, 3),
    (0x14, 1), (0x15, 3), (0x18, 4), (0x1c, 3), (0x1f, 4), (0x23, 5), (0x28, 5), (0x2d, 3),
    (0x30, 8), (0x38, 5), (0x3d, 8), (0x45, 5), (0x4a, 5), (0x4f, 2), (0x51, 3), (0x54, 3),
    (0x57, 5), (0x5c, 3), (0x5f, 5), (0x64, 5), (0x69, 4), (0x6d, 2), (0x6f, 6), (0x75, 5),
    (0x7a, 3), (0x7d, 2), (0x7f, 6), (0x85, 3), (0x88, 8), (0x90, 2), (0x92, 4), (0x96, 3),
    (0x99, 5), (0x9e, 5), (0xa8, 5), (0xad, 5), (0xb2, 4), (0xb6, 6), (0xbc, 3), (0xbf, 4),
    (0xc3, 4), (0xc7, 4), (0xcb, 4), (0xcf, 6), (0xd5, 2), (0xd7, 5), (0xdc, 5), (0xe1, 3),
    (0xe4, 5), (0xe9, 3), (0xec, 6), (0xf2, 3), (0xf5, 2), (0xf7, 5), (0xfc, 2), (0xfe, 2),
    (0x100, 6), (0x106, 2), (0x108, 3), (0x10b, 3), (0x10e, 2), (0x110, 3), (0x113, 3), (0x116, 2),
    (0x118, 3), (0x11b, 5), (0x120, 2), (0x122, 5), (0x127, 7), (0x12e, 5), (0x133, 5), (0x138, 6),
    (0x13e, 4), (0x142, 5), (0x147, 6), (0x14d, 3), (0x150, 3), (0x153, 5), (0x158, 3), (0x15b, 2),
    (0x15d, 2), (0x15f, 5), (0x164, 3), (0x167, 4), (0x16b, 6), (0x171, 5), (0x176, 4), (0x17a, 4),
    (0x17e, 6), (0x184, 6), (0x18a, 2), (0x18c, 4), (0x190, 3), (0x193, 6), (0x199, 5), (0x19e, 3),
    (0x1a1, 11), (0x1ac, 4), (0x1b0, 5), (0x1b5, 3), (0x1b8, 4), (0x1bc, 4), (0x1c0, 4), (0x1c4, 3),
    (0x1c7, 3), (0x1ca, 2), (0x1cc, 4), (0x1d0, 6), (0x1d6, 10), (0x1e0, 5), (0x1e5, 5), (0x1ea, 2),
    (0x1ec, 2), (0x1ee, 5), (0x1f3, 2), (0x1f5, 5), (0x1fa, 5), (0x1ff, 4), (0x203, 10), (0x20d, 4),
    (0x211, 4), (0x215, 7), (0x21c, 3), (0x21f, 4), (0x223, 4), (0x227, 9), (0x230, 4), (0x234, 3),
    (0x237, 5), (0x23c, 3), (0x23f, 3), (0x242, 5), (0x247, 5), (0x24c, 4), (0x250, 8), (0x258, 5),
    (0x25d, 5), (0x262, 4), (0x266, 1), (0x267, 1), (0x268, 2), (0x26a, 2), (0x26c, 2), (0x26e, 2),
    (0x270, 5), (0x278, 5), (0x27d, 2), (0x27f, 4), (0x283, 2), (0x285, 5), (0x28a, 5), (0x28f, 3),
    (0x292, 5), (0x297, 3), (0x29a, 6), (0x2a0, 5), (0x2a5, 2), (0x2a7, 2), (0x2a9, 5), (0x2ae, 5),
    (0x2b8, 5), (0x2bd, 2), (0x2bf, 5), (0x2c4, 5), (0x2c9, 10), (0x2d3, 9), (0x2dc, 3), (0x2df, 4),
    (0x2e3, 4), (0x2e7, 3), (0x2ea, 4), (0x2ee, 4), (0x2f2, 4), (0x2f6, 5), (0x2fb, 6), (0x301, 5),
    (0x310, 5), (0x315, 5), (0x31a, 3), (0x31d, 5), (0x328, 2), (0x32a, 3), (0x32d, 5), (0x332, 5),
    (0x337, 5), (0x33c, 5), (0x341, 5), (0x346, 5), (0x34b, 5), (0x350, 7), (0x357, 5), (0x35c, 5),
    (0x361, 5), (0x366, 10)]
  relocs := [⟨0x39, .plt32, "strlen", (-4)⟩, ⟨0x46, .plt32, "malloc", (-4)⟩,
    ⟨0x65, .plt32, "encode", (-4)⟩, ⟨0xe5, .plt32, "sscanf", (-4)⟩, ⟨0x123, .plt32, "printf", (-4)⟩,
    ⟨0x12a, .pc32, "stdout", (-4)⟩, ⟨0x12f, .plt32, "fflush", (-4)⟩,
    ⟨0x160, .plt32, "forward", (-4)⟩, ⟨0x1e6, .plt32, "putchar", (-4)⟩,
    ⟨0x1f6, .plt32, "__clock_gettime", (-4)⟩, ⟨0x218, .pc32, "stderr", (-4)⟩,
    ⟨0x254, .pc32, ".rodata", 1956⟩, ⟨0x259, .plt32, "fprintf", (-4)⟩,
    ⟨0x271, .plt32, "free", (-4)⟩, ⟨0x293, .plt32, "sscanf", (-4)⟩,
    ⟨0x2c0, .plt32, "__clock_gettime", (-4)⟩, ⟨0x316, .plt32, "sample.part.0", (-4)⟩,
    ⟨0x338, .plt32, "putchar", (-4)⟩, ⟨0x353, .pc32, "stderr", (-4)⟩,
    ⟨0x358, .plt32, "fwrite", (-4)⟩, ⟨0x362, .plt32, "exit", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x9 (.node 0x11 (.node 0x2d (.node 0x75 (.node 0xfe
    (.node 0x20d .nil .nil) (.node 0x332 .nil .nil)) (.node 0x17a (.node 0x28f .nil .nil) .nil))
    (.node 0xbf (.node 0x138 (.node 0x258 .nil .nil) .nil) (.node 0x1c4
    (.node 0x2df .nil .nil) .nil))) (.node 0x54 (.node 0x96 (.node 0x116 (.node 0x234 .nil .nil)
    (.node 0x35c .nil .nil)) (.node 0x19e (.node 0x2ae .nil .nil) .nil)) (.node 0xe1 (.node 0x15b
    (.node 0x26e .nil .nil) .nil) (.node 0x1ea (.node 0x301 .nil .nil) .nil)))) (.node 0x1c
    (.node 0x45 (.node 0x85 (.node 0x10b (.node 0x21f .nil .nil) (.node 0x346 .nil .nil))
    (.node 0x18c (.node 0x2a0 .nil .nil) .nil)) (.node 0xcf (.node 0x14d
    (.node 0x267 .nil .nil) .nil) (.node 0x1d0 (.node 0x2ee .nil .nil) .nil))) (.node 0x64
    (.node 0xad (.node 0x122 (.node 0x242 .nil .nil) .nil) (.node 0x1b5
    (.node 0x2c4 .nil .nil) .nil)) (.node 0xf2 (.node 0x167 (.node 0x27f .nil .nil) .nil)
    (.node 0x1f5 (.node 0x31d .nil .nil) .nil))))) (.node 0xe (.node 0x15 (.node 0x38 (.node 0x7d
    (.node 0x106 (.node 0x215 .nil .nil) (.node 0x33c .nil .nil)) (.node 0x184
    (.node 0x297 .nil .nil) .nil)) (.node 0xc7 (.node 0x142 (.node 0x262 .nil .nil) .nil)
    (.node 0x1ca (.node 0x2e7 .nil .nil) .nil))) (.node 0x5c (.node 0x9e (.node 0x11b
    (.node 0x23c .nil .nil) (.node 0x366 .nil .nil)) (.node 0x1ac (.node 0x2bd .nil .nil) .nil))
    (.node 0xe9 (.node 0x15f (.node 0x278 .nil .nil) .nil) (.node 0x1ee
    (.node 0x315 .nil .nil) .nil)))) (.node 0x23 (.node 0x4f (.node 0x90 (.node 0x110
    (.node 0x227 .nil .nil) (.node 0x350 .nil .nil)) (.node 0x193 (.node 0x2a7 .nil .nil) .nil))
    (.node 0xd7 (.node 0x153 (.node 0x26a .nil .nil) .nil) (.node 0x1e0
    (.node 0x2f6 .nil .nil) .nil))) (.node 0x6d (.node 0xb6 (.node 0x12e
    (.node 0x24c .nil .nil) .nil) (.node 0x1bc (.node 0x2d3 .nil .nil) .nil)) (.node 0xf7
    (.node 0x171 (.node 0x285 .nil .nil) .nil) (.node 0x1ff (.node 0x32a .nil .nil) .nil))))))
    (.node 0x7 (.node 0xb (.node 0x14 (.node 0x30 (.node 0x7a (.node 0x100 (.node 0x211 .nil .nil)
    (.node 0x337 .nil .nil)) (.node 0x17e (.node 0x292 .nil .nil) .nil)) (.node 0xc3 (.node 0x13e
    (.node 0x25d .nil .nil) .nil) (.node 0x1c7 (.node 0x2e3 .nil .nil) .nil))) (.node 0x57
    (.node 0x99 (.node 0x118 (.node 0x237 .nil .nil) (.node 0x361 .nil .nil)) (.node 0x1a1
    (.node 0x2b8 .nil .nil) .nil)) (.node 0xe4 (.node 0x15d (.node 0x270 .nil .nil) .nil)
    (.node 0x1ec (.node 0x310 .nil .nil) .nil)))) (.node 0x1f (.node 0x4a (.node 0x88 (.node 0x10e
    (.node 0x223 .nil .nil) (.node 0x34b .nil .nil)) (.node 0x190 (.node 0x2a5 .nil .nil) .nil))
    (.node 0xd5 (.node 0x150 (.node 0x268 .nil .nil) .nil) (.node 0x1d6
    (.node 0x2f2 .nil .nil) .nil))) (.node 0x69 (.node 0xb2 (.node 0x127
    (.node 0x247 .nil .nil) .nil) (.node 0x1b8 (.node 0x2c9 .nil .nil) .nil)) (.node 0xf5
    (.node 0x16b (.node 0x283 .nil .nil) .nil) (.node 0x1fa (.node 0x328 .nil .nil) .nil)))))
    (.node 0x10 (.node 0x18 (.node 0x3d (.node 0x7f (.node 0x108 (.node 0x21c .nil .nil)
    (.node 0x341 .nil .nil)) (.node 0x18a (.node 0x29a .nil .nil) .nil)) (.node 0xcb (.node 0x147
    (.node 0x266 .nil .nil) .nil) (.node 0x1cc (.node 0x2ea .nil .nil) .nil))) (.node 0x5f
    (.node 0xa8 (.node 0x120 (.node 0x23f .nil .nil) .nil) (.node 0x1b0
    (.node 0x2bf .nil .nil) .nil)) (.node 0xec (.node 0x164 (.node 0x27d .nil .nil) .nil)
    (.node 0x1f3 (.node 0x31a .nil .nil) .nil)))) (.node 0x28 (.node 0x51 (.node 0x92 (.node 0x113
    (.node 0x230 .nil .nil) (.node 0x357 .nil .nil)) (.node 0x199 (.node 0x2a9 .nil .nil) .nil))
    (.node 0xdc (.node 0x158 (.node 0x26c .nil .nil) .nil) (.node 0x1e5
    (.node 0x2fb .nil .nil) .nil))) (.node 0x6f (.node 0xbc (.node 0x133
    (.node 0x250 .nil .nil) .nil) (.node 0x1c0 (.node 0x2dc .nil .nil) .nil)) (.node 0xfc
    (.node 0x176 (.node 0x28a .nil .nil) .nil) (.node 0x203 (.node 0x32d .nil .nil) .nil)))))))
  firsts := (.node 0x0 (.node 0x9 (.node 0x14 (.node 0x2a (.node 0x40 (.node 0x74 .nil .nil)
    (.node 0xba .nil .nil)) (.node 0x55 (.node 0x9b .nil .nil) .nil)) (.node 0x34 (.node 0x4c
    (.node 0x7c .nil .nil) (.node 0xc2 .nil .nil)) (.node 0x62 (.node 0xa8 .nil .nil) .nil)))
    (.node 0x1f (.node 0x2e (.node 0x45 (.node 0x77 .nil .nil) (.node 0xbf .nil .nil)) (.node 0x5d
    (.node 0xa1 .nil .nil) .nil)) (.node 0x3b (.node 0x50 (.node 0x90 .nil .nil)
    (.node 0xc9 .nil .nil)) (.node 0x6a (.node 0xb7 .nil .nil) .nil)))) (.node 0x12 (.node 0x1c
    (.node 0x2c (.node 0x42 (.node 0x75 .nil .nil) (.node 0xbc .nil .nil)) (.node 0x5a
    (.node 0x9c .nil .nil) .nil)) (.node 0x39 (.node 0x4e (.node 0x86 .nil .nil)
    (.node 0xc7 .nil .nil)) (.node 0x66 (.node 0xab .nil .nil) .nil))) (.node 0x23 (.node 0x30
    (.node 0x48 (.node 0x79 .nil .nil) (.node 0xc1 .nil .nil)) (.node 0x61
    (.node 0xa3 .nil .nil) .nil)) (.node 0x3d (.node 0x53 (.node 0x99 .nil .nil) .nil) (.node 0x72
    (.node 0xb8 .nil .nil) .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 2, 1, 1, 2, 1, 3]
    (.node [2, 2, 2, 2, 2, 2, 1, 3] (.node [2, 2] (.node [2, 1] (.node [1] .nil .nil)
    (.node [2, 0] .nil .nil)) (.node [2, 2, 2, 2, 3] (.node [2] .nil .nil) .nil))
    (.node [2, 2, 2, 2, 3] (.node [2, 3] (.node [2, 2, 2, 2, 3, 2, 2, 2, 2, 2] .nil .nil)
    (.node [2, 2, 2, 2, 3] .nil .nil)) (.node [2, 2, 4, 1] (.node [2, 2, 3] .nil .nil) .nil)))
    (.node [2, 2, 4, 1] (.node [2, 2] (.node [2, 3, 1] (.node [2, 1] .nil .nil)
    (.node [2, 3] .nil .nil)) (.node [2, 2, 4, 1] (.node [2, 1] .nil .nil) .nil)) (.node [2, 1]
    (.node [2, 2, 1] (.node [2, 2, 3, 3, 3, 3, 3, 3, 0] .nil .nil) (.node [1] .nil .nil))
    (.node [2, 4, 3, 2, 2, 2, 2, 1] (.node [0] .nil .nil) .nil)))) (.node [2, 3] (.node [2, 4, 1]
    (.node [2, 1] (.node [2, 3, 1] (.node [2, 3] .nil .nil) (.node [2, 2, 0] .nil .nil))
    (.node [2, 4, 1] (.node [2, 2, 2, 2, 3] .nil .nil) .nil)) (.node [2, 1] (.node [2, 1]
    (.node [2, 2, 2, 2, 2, 2, 3, 3, 3, 3] .nil .nil) (.node [2, 3] .nil .nil)) (.node [2, 2, 1, 1]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1] .nil .nil) .nil))) (.node [2, 1, 2, 1, 2, 1, 0]
    (.node [2, 2, 2, 1] (.node [2, 2, 2, 3] (.node [2, 2, 3] .nil .nil) (.node [0] .nil .nil))
    (.node [1] (.node [2, 2, 2, 2, 0] .nil .nil) .nil)) (.node [2, 2, 1] (.node [2, 2]
    (.node [2, 1] .nil .nil) .nil) (.node [2, 1] (.node [2, 3] .nil .nil) .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fff7 (.node 0x6dff81ffc0fc39 (.node 0x6dff81ffc07f7e
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc07f7f .nil .nil))
    (.node 0x6dff81ffc0ff1b (.node 0x6dff81ffc0ff3a .nil .nil) .nil)) (.node 0x6dff81ffc0ff3a
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff38 .nil .nil) (.node 0x6dff81ffc0ff39 .nil .nil))
    (.node 0x6dff81ff407f7b (.node 0x6dff81ffc0ff3f .nil .nil) .nil))) (.node 0x6dff81ffc0bf7d
    (.node 0x6dff81ffc0ef3a (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff7e
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil)) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7e
    (.node 0x6dff81ffc00f57 .nil .nil) (.node 0x0 .nil .nil)) (.node 0x6dff81fec0ff7f
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil)))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7c
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7b (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc06f3a .nil .nil)) (.node 0x6dff81ffc0ff3f
    (.node 0x6dff81ffc0ff3a .nil .nil) .nil)) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81fec07f7b
    (.node 0x6dff81ffc0ef3a .nil .nil) .nil))) (.node 0x6dff81ffc0ff33 (.node 0x6dff81ffc0ef3b
    (.node 0x6dff81ffc0ff3e (.node 0x6dff81ffc0ff3f .nil .nil) (.node 0x6dff81ffc00f57 .nil .nil))
    (.node 0x6dff81ffc8ff7f (.node 0x6dff81ffc0ef7e .nil .nil) .nil)) (.node 0x6dff81ffc0ff7e
    (.node 0x6dff81ffc0bf13 (.node 0x6dff81ffc0ff3a .nil .nil) .nil) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 201)

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 199) (movR32Imm32Effect (π.pc code 199) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (movR32Imm32Effect (π.pc code 199) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 200) (callEffect (fun _ => (π.sym "exit")) (π.pc code 201)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 200) (ForAllInputs (DataPushPre (π.pc code 200))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 201)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 201⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 53, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 194) (movR32Imm32Effect (π.pc code 194) 5 7 0x4131a0) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 194) (fun s => s.RIP = (π.pc code 194)) (movR32Imm32Effect (π.pc code 194) 5 7 0x4131a0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 195) (movR32Imm32Effect (π.pc code 195) 5 2 0x35) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 195) (fun s => s.RIP = (π.pc code 195)) (movR32Imm32Effect (π.pc code 195) 5 2 0x35) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 196) (movR32Imm32Effect (π.pc code 196) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (movR32Imm32Effect (π.pc code 196) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 197) (movR64M64Effect (π.pc code 197) 1 (.rip (π.rel32 code 18))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 197) (ForAllInputs (DataLoadPre (π.pc code 197) (fun s => AddrMode.addr (.rip (π.rel32 code 18)) s ((π.pc code 197) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 197) 1 (.rip (π.rel32 code 18))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 198) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 199)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 198) (ForAllInputs (DataPushPre (π.pc code 198))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 199)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 199⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 61), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 52, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b50 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 37, RegMap.args (entryMap (live 50)) 55⟩)

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 191) (movR32Imm32Effect (π.pc code 191) 5 7 0xa) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (movR32Imm32Effect (π.pc code 191) 5 7 0xa) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 192) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 193)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 192) (ForAllInputs (DataPushPre (π.pc code 192))) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 193)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 193⟩) #v[]
    (.terminate (.call ⟨.fn "putchar", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 50, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 188) (xorR32R32Effect (π.pc code 188) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 188) (fun s => s.RIP = (π.pc code 188)) (xorR32R32Effect (π.pc code 188) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 189) (xorR32R32Effect (π.pc code 189) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (xorR32R32Effect (π.pc code 189) 3 15 15) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 186) (movR32R32Effect (π.pc code 186) 3 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 186) (fun s => s.RIP = (π.pc code 186)) (movR32R32Effect (π.pc code 186) 3 15 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 184) (movR64M64Effect (π.pc code 184) 7 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 184) (ForAllInputs (DataLoadPre (π.pc code 184) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 184) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 184) 7 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 185) (callEffect (fun _ => (π.sym "sample.part.0")) (π.pc code 186)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 185) (ForAllInputs (DataPushPre (π.pc code 185))) (callEffect (fun _ => (π.sym "sample.part.0")) (π.pc code 186)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 186⟩) #v[]
    (.terminate (.call ⟨.fn "sample.part.0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 47, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b45 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 32, RegMap.args (entryMap (live 45)) 55⟩)

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 171) (movR64M64Effect (π.pc code 171) 6 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 171) (ForAllInputs (DataLoadPre (π.pc code 171) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 171) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 171) 6 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 172) (movR64Imm64Effect (π.pc code 172) 0 0x431bde82d7b634db) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 172) (fun s => s.RIP = (π.pc code 172)) (movR64Imm64Effect (π.pc code 172) 0 0x431bde82d7b634db) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 173) (imulR64M64Imm32Effect (π.pc code 173) 9 12 (.sib 4 none 0 (.d8 0x40)) 0x3e8) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 173) (ForAllInputs (DataLoadPre (π.pc code 173) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 173) + BitVec.ofNat 64 9)) 8)) (imulR64M64Imm32Effect (π.pc code 173) 9 12 (.sib 4 none 0 (.d8 0x40)) 0x3e8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 174) (imulR64Effect (π.pc code 174) 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6, .gpr 0] []) (.reg (.gpr 2))) #v[55, 57]
    (.letOp (n := 62) (.exec (π.pc code 174) (fun s => s.RIP = (π.pc code 174)) (imulR64Effect (π.pc code 174) 6) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 57]
    (.letOp (n := 63) (.out (π.pc code 175) (sarR64Effect (π.pc code 175) 4 6 63) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (sarR64Effect (π.pc code 175) 4 6 63) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 176) (sarR64Effect (π.pc code 176) 4 2 18) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 176) (fun s => s.RIP = (π.pc code 176)) (sarR64Effect (π.pc code 176) 4 2 18) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 177) (subR64R64Effect (π.pc code 177) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 6] []) (.reg (.gpr 2))) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (subR64R64Effect (π.pc code 177) 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[65, 63]
    (.letOp (n := 69) (.out (π.pc code 178) (leaR64Effect (π.pc code 178) 0 (.sib 12 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12, .gpr 2] []) (.reg (.gpr 0))) #v[59, 67]
    (.letOp (n := 70) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (leaR64Effect (π.pc code 178) 0 (.sib 12 (some 2) 0 .none)) (Reg.operands [.gpr 12, .gpr 2] [])) #v[59, 67]
    (.letOp (n := 71) (.exec (π.pc code 179) (ForAllInputs (DataStorePre (π.pc code 179) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 179) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 179) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[69, 4]
    (.letOp (n := 72) (.out (π.pc code 180) (leaR64Effect (π.pc code 180) 0 (.base 3 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 73) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (leaR64Effect (π.pc code 180) 0 (.base 3 (.d8 0x1))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 74) (.out (π.pc code 181) (cmpMREffect (π.pc code 181) 5 64 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[72, 4]
    (.letOp (n := 75) (.exec (π.pc code 181) (ForAllInputs (DataLoadPre (π.pc code 181) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 181) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 181) 5 64 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[72, 4]
    (.letOp (n := 76) (.pure (condOp 5)) #v[74]
    (.terminate (.condBr (Fin.last 76) ⟨.local 22, RegMap.args [(0, 72), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (19, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩ ⟨.local 45, RegMap.args [(0, 72), (1, 1), (2, 67), (3, 3), (4, 4), (5, 5), (6, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (19, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 168) (leaR64Effect (π.pc code 168) 6 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (leaR64Effect (π.pc code 168) 6 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 169) (xorR32R32Effect (π.pc code 169) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (xorR32R32Effect (π.pc code 169) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 170) (callEffect (fun _ => (π.sym "__clock_gettime")) (π.pc code 171)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 170) (ForAllInputs (DataPushPre (π.pc code 170))) (callEffect (fun _ => (π.sym "__clock_gettime")) (π.pc code 171)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 171⟩) #v[]
    (.terminate (.call ⟨.fn "__clock_gettime", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 44, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 163) (movzxR32M8Effect (π.pc code 163) 5 0 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 163) (ForAllInputs (DataLoadPre (π.pc code 163) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 163) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 163) 5 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 164) (addR32R32Effect (π.pc code 164) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (addR32R32Effect (π.pc code 164) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.out (π.pc code 165) (cdqeEffect (π.pc code 165) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (cdqeEffect (π.pc code 165) 2) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 166) (leaR64Effect (π.pc code 166) 12 (.sib 13 (some 0) 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 13, .gpr 0] []) (.reg (.gpr 12))) #v[13, 59]
    (.letOp (n := 62) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (leaR64Effect (π.pc code 166) 12 (.sib 13 (some 0) 0 (.d8 0x20))) (Reg.operands [.gpr 13, .gpr 0] [])) #v[13, 59]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 61), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 161) (cmpR32Imm8Effect (π.pc code 161) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (cmpR32Imm8Effect (π.pc code 161) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 42, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 156) (xorR32R32Effect (π.pc code 156) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (xorR32R32Effect (π.pc code 156) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 157) (leaR64Effect (π.pc code 157) 2 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (leaR64Effect (π.pc code 157) 2 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 158) (movR32Imm32Effect (π.pc code 158) 5 6 0x413077) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (movR32Imm32Effect (π.pc code 158) 5 6 0x413077) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 159) (movR64R64Effect (π.pc code 159) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 62) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movR64R64Effect (π.pc code 159) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 63) (.out (π.pc code 160) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 161)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 160) (ForAllInputs (DataPushPre (π.pc code 160))) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 161)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 161⟩) #v[]
    (.terminate (.call ⟨.fn "sscanf", RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 41, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 155) (addR64Imm8Effect (π.pc code 155) 12 0x1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (addR64Imm8Effect (π.pc code 155) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 40, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 153) (cmpM8Imm8Effect (π.pc code 153) 5 (.sib 12 none 0 .none) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 153) (ForAllInputs (DataLoadPre (π.pc code 153) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 153) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 153) 5 (.sib 12 none 0 .none) 0x20) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 40, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 39, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 144) (movR64M64Effect (π.pc code 144) 7 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 144) (ForAllInputs (DataLoadPre (π.pc code 144) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 144) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 144) 7 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 145) (addR64Imm8Effect (π.pc code 145) 4 0x58) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (addR64Imm8Effect (π.pc code 145) 4 0x58) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 146) (popR64Effect (π.pc code 146) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 60) (.out (π.pc code 146) (popR64Effect (π.pc code 146) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 146) (ForAllInputs (DataPopPre (π.pc code 146))) (popR64Effect (π.pc code 146) 1 3) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 62) (.out (π.pc code 147) (popR64Effect (π.pc code 147) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 147) (popR64Effect (π.pc code 147) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 147) (ForAllInputs (DataPopPre (π.pc code 147))) (popR64Effect (π.pc code 147) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 148) (popR64Effect (π.pc code 148) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 148) (popR64Effect (π.pc code 148) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 148) (ForAllInputs (DataPopPre (π.pc code 148))) (popR64Effect (π.pc code 148) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 149) (popR64Effect (π.pc code 149) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 149) (popR64Effect (π.pc code 149) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 149) (ForAllInputs (DataPopPre (π.pc code 149))) (popR64Effect (π.pc code 149) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 150) (popR64Effect (π.pc code 150) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 150) (popR64Effect (π.pc code 150) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 150) (ForAllInputs (DataPopPre (π.pc code 150))) (popR64Effect (π.pc code 150) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 151) (popR64Effect (π.pc code 151) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 151) (popR64Effect (π.pc code 151) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 151) (ForAllInputs (DataPopPre (π.pc code 151))) (popR64Effect (π.pc code 151) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.terminate (.br ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 59), (4, 75), (5, 62), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 134) (sarR64Effect (π.pc code 134) 4 2 18) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (sarR64Effect (π.pc code 134) 4 2 18) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 135) (subR64R64Effect (π.pc code 135) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 6] []) (.reg (.gpr 2))) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (subR64R64Effect (π.pc code 135) 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.out (π.pc code 136) (movR32Imm32Effect (π.pc code 136) 5 6 0x4130a0) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (movR32Imm32Effect (π.pc code 136) 5 6 0x4130a0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 137) (addR64R64Effect (π.pc code 137) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 2] []) (.reg (.gpr 1))) #v[1, 57]
    (.letOp (n := 62) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (addR64R64Effect (π.pc code 137) 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 57]
    (.letOp (n := 63) (.out (π.pc code 138) (subR64R64Effect (π.pc code 138) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[61, 0]
    (.letOp (n := 64) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (subR64R64Effect (π.pc code 138) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[61, 0]
    (.letOp (n := 65) (.out (π.pc code 139) (movR32Imm32Effect (π.pc code 139) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (movR32Imm32Effect (π.pc code 139) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 140) (cvtsi2sdXmmR64Effect (π.pc code 140) 5 1 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .gpr 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 63, 39]
    (.letOp (n := 68) (.out (π.pc code 140) (cvtsi2sdXmmR64Effect (π.pc code 140) 5 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .gpr 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 63, 39]
    (.letOp (n := 69) (.exec (π.pc code 140) (FpMasked (fun s => s.RIP = (π.pc code 140))) (cvtsi2sdXmmR64Effect (π.pc code 140) 5 1 1) (Reg.operands [.xmm 1, .gpr 1, .mxcsr] [])) #v[24, 63, 39]
    (.letOp (n := 70) (.out (π.pc code 141) (divsdXmmXmmEffect (π.pc code 141) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 68, 67]
    (.letOp (n := 71) (.out (π.pc code 141) (divsdXmmXmmEffect (π.pc code 141) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 68, 67]
    (.letOp (n := 72) (.exec (π.pc code 141) (FpMasked (fun s => s.RIP = (π.pc code 141))) (divsdXmmXmmEffect (π.pc code 141) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 68, 67]
    (.letOp (n := 73) (.out (π.pc code 142) (mulsdXmmM64Effect (π.pc code 142) 8 0 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[71, 70]
    (.letOp (n := 74) (.out (π.pc code 142) (mulsdXmmM64Effect (π.pc code 142) 8 0 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[71, 70]
    (.letOp (n := 75) (.exec (π.pc code 142) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 142) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 142) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 142) 8 0 (.rip (π.rel32 code 11))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[71, 70]
    (.letOp (n := 76) (.out (π.pc code 143) (callEffect (fun _ => (π.sym "fprintf")) (π.pc code 144)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 77) (.exec (π.pc code 143) (ForAllInputs (DataPushPre (π.pc code 143))) (callEffect (fun _ => (π.sym "fprintf")) (π.pc code 144)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 78) (.const ⟨64, π.pc code 144⟩) #v[]
    (.terminate (.call ⟨.fn "fprintf", RegMap.args [(0, 65), (1, 63), (2, 57), (3, 3), (4, 76), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 74), (24, 68), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 73), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩ { target := .local 37, kept := #v[], arity := rfl, guard := some (Fin.last 78) })))))))))))))))))))))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 124) (movR64M64Effect (π.pc code 124) 6 (.sib 4 none 0 (.d8 0x48))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 124) (ForAllInputs (DataLoadPre (π.pc code 124) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 124) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 124) 6 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 125) (pxorXmmXmmEffect (π.pc code 125) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (pxorXmmXmmEffect (π.pc code 125) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 59) (.out (π.pc code 126) (movR64Imm64Effect (π.pc code 126) 0 0x431bde82d7b634db) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (movR64Imm64Effect (π.pc code 126) 0 0x431bde82d7b634db) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 127) (pxorXmmXmmEffect (π.pc code 127) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 62) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (pxorXmmXmmEffect (π.pc code 127) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 63) (.out (π.pc code 128) (cvtsi2sdXmmR32Effect (π.pc code 128) 4 0 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .gpr 5, .mxcsr] []) (.reg (.mxcsr))) #v[57, 5, 39]
    (.letOp (n := 64) (.out (π.pc code 128) (cvtsi2sdXmmR32Effect (π.pc code 128) 4 0 5) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .gpr 5, .mxcsr] []) (.reg (.xmm 0))) #v[57, 5, 39]
    (.letOp (n := 65) (.exec (π.pc code 128) (FpMasked (fun s => s.RIP = (π.pc code 128))) (cvtsi2sdXmmR32Effect (π.pc code 128) 4 0 5) (Reg.operands [.xmm 0, .gpr 5, .mxcsr] [])) #v[57, 5, 39]
    (.letOp (n := 66) (.out (π.pc code 129) (movR64M64Effect (π.pc code 129) 7 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 67) (.exec (π.pc code 129) (ForAllInputs (DataLoadPre (π.pc code 129) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 129) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 129) 7 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.out (π.pc code 130) (imulR64Effect (π.pc code 130) 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6, .gpr 0] []) (.reg (.gpr 2))) #v[55, 59]
    (.letOp (n := 69) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (imulR64Effect (π.pc code 130) 6) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 59]
    (.letOp (n := 70) (.out (π.pc code 131) (sarR64Effect (π.pc code 131) 4 6 63) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 71) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (sarR64Effect (π.pc code 131) 4 6 63) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 72) (.out (π.pc code 132) (movR64M64Effect (π.pc code 132) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 73) (.exec (π.pc code 132) (ForAllInputs (DataLoadPre (π.pc code 132) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 132) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 132) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 74) (.out (π.pc code 133) (imulR64M64Imm32Effect (π.pc code 133) 9 1 (.sib 4 none 0 (.d8 0x40)) 0x3e8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 75) (.exec (π.pc code 133) (ForAllInputs (DataLoadPre (π.pc code 133) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 133) + BitVec.ofNat 64 9)) 8)) (imulR64M64Imm32Effect (π.pc code 133) 9 1 (.sib 4 none 0 (.d8 0x40)) 0x3e8) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 36, RegMap.args [(0, 72), (1, 74), (2, 68), (3, 3), (4, 4), (5, 5), (6, 70), (7, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 64), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 121) (leaR64Effect (π.pc code 121) 6 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (leaR64Effect (π.pc code 121) 6 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 122) (xorR32R32Effect (π.pc code 122) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (xorR32R32Effect (π.pc code 122) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 123) (callEffect (fun _ => (π.sym "__clock_gettime")) (π.pc code 124)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 123) (ForAllInputs (DataPushPre (π.pc code 123))) (callEffect (fun _ => (π.sym "__clock_gettime")) (π.pc code 124)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 124⟩) #v[]
    (.terminate (.call ⟨.fn "__clock_gettime", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 35, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 119) (testR32R32Effect (π.pc code 119) 2 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 56) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (testR32R32Effect (π.pc code 119) 2 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 117) (movR32Imm32Effect (π.pc code 117) 5 7 0xa) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (movR32Imm32Effect (π.pc code 117) 5 7 0xa) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 118) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 119)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 118) (ForAllInputs (DataPushPre (π.pc code 118))) (callEffect (fun _ => (π.sym "putchar")) (π.pc code 119)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 119⟩) #v[]
    (.terminate (.call ⟨.fn "putchar", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 33, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (fun _ => nopEffect (π.pc code 116) 10) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 114) (cmpR32Imm8Effect (π.pc code 114) 4 15 0x1) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (cmpR32Imm8Effect (π.pc code 114) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (movssXmmM32Effect (π.pc code 106) 5 1 (.sib 6 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 6, .gpr 2] []) (.reg (.xmm 1))) #v[6, 2]
    (.letOp (n := 56) (.exec (π.pc code 106) (ForAllInputs (DataLoadPre (π.pc code 106) (fun s => AddrMode.addr (.sib 6 (some 2) 2 .none) s ((π.pc code 106) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 106) 5 1 (.sib 6 (some 2) 2 .none)) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 57) (.out (π.pc code 107) (comissXmmXmmEffect (π.pc code 107) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 107) (comissXmmXmmEffect (π.pc code 107) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[55, 23, 39]
    (.letOp (n := 59) (.out (π.pc code 107) (comissXmmXmmEffect (π.pc code 107) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[55, 23, 39]
    (.letOp (n := 60) (.exec (π.pc code 107) (FpMasked (fun s => s.RIP = (π.pc code 107))) (comissXmmXmmEffect (π.pc code 107) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 61) (.out (π.pc code 108) (maxssXmmXmmEffect (π.pc code 108) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 57]
    (.letOp (n := 62) (.out (π.pc code 108) (maxssXmmXmmEffect (π.pc code 108) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 57]
    (.letOp (n := 63) (.exec (π.pc code 108) (FpMasked (fun s => s.RIP = (π.pc code 108))) (maxssXmmXmmEffect (π.pc code 108) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 57]
    (.letOp (n := 64) (.out (π.pc code 109) (atFlags (condHolds 7) (cmovR32R32Effect (π.pc code 109) 4 15 2)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 15))) #v[15, 2, 58, 59]
    (.letOp (n := 65) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (atFlags (condHolds 7) (cmovR32R32Effect (π.pc code 109) 4 15 2)) (Reg.operands [.gpr 15, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[15, 2, 58, 59]
    (.letOp (n := 66) (.out (π.pc code 110) (addR64Imm8Effect (π.pc code 110) 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 67) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (addR64Imm8Effect (π.pc code 110) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 68) (.out (π.pc code 111) (movapsXmmXmmEffect (π.pc code 111) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[62]
    (.letOp (n := 69) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (movapsXmmXmmEffect (π.pc code 111) 3 0 1) (Reg.operands [.xmm 1] [])) #v[62]
    (.letOp (n := 70) (.out (π.pc code 112) (cmpR64R64Effect (π.pc code 112) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[0, 66]
    (.letOp (n := 71) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (cmpR64R64Effect (π.pc code 112) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 66]
    (.letOp (n := 72) (.pure (condOp 5)) #v[70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 64), (19, 70), (22, 22), (23, 68), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 66), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 64), (19, 70), (22, 22), (23, 68), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR32Imm32Effect (π.pc code 102) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (movR32Imm32Effect (π.pc code 102) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 103) (xorR32R32Effect (π.pc code 103) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (xorR32R32Effect (π.pc code 103) 3 15 15) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (fun _ => nopEffect (π.pc code 104) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (fun _ => nopEffect (π.pc code 105) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 98) (movR32M32LowEffect (π.pc code 98) 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 98) (ForAllInputs (DataLoadPre (π.pc code 98) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 98) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 98) 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 99) (movssXmmM32Effect (π.pc code 99) 4 0 (.base 6 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 6] []) (.reg (.xmm 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 99) (ForAllInputs (DataLoadPre (π.pc code 99) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 99) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 99) 4 0 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 100) (cmpR32Imm8Effect (π.pc code 100) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.out (π.pc code 100) (cmpR32Imm8Effect (π.pc code 100) 3 0 0x1) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[55]
    (.letOp (n := 61) (.out (π.pc code 100) (cmpR32Imm8Effect (π.pc code 100) 3 0 0x1) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (cmpR32Imm8Effect (π.pc code 100) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.pure (condOp 14)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 48, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (20, 60), (21, 61), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 28, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 59), (20, 60), (21, 61), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b26 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 5)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 46, RegMap.args (entryMap (live 26)) 56⟩ ⟨.local 27, RegMap.args (entryMap (live 26)) 56⟩))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (movR64M64Effect (π.pc code 93) 0 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 93) (ForAllInputs (DataLoadPre (π.pc code 93) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 93) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 93) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 94) (pxorXmmXmmEffect (π.pc code 94) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 58) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (pxorXmmXmmEffect (π.pc code 94) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 59) (.out (π.pc code 95) (ucomissXmmM32Effect (π.pc code 95) 4 2 (.base 0 (.d8 0x10))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 0] []) (.reg (.mxcsr))) #v[57, 39, 55]
    (.letOp (n := 60) (.out (π.pc code 95) (ucomissXmmM32Effect (π.pc code 95) 4 2 (.base 0 (.d8 0x10))) (EffectPart.reads (.flag .PF) [.xmm 2, .mxcsr, .gpr 0] []) (.flag .PF)) #v[57, 39, 55]
    (.letOp (n := 61) (.out (π.pc code 95) (ucomissXmmM32Effect (π.pc code 95) 4 2 (.base 0 (.d8 0x10))) (EffectPart.reads (.flag .ZF) [.xmm 2, .mxcsr, .gpr 0] []) (.flag .ZF)) #v[57, 39, 55]
    (.letOp (n := 62) (.exec (π.pc code 95) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 95) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 95) + BitVec.ofNat 64 4)) 4))) (ucomissXmmM32Effect (π.pc code 95) 4 2 (.base 0 (.d8 0x10))) (Reg.operands [.xmm 2, .mxcsr, .gpr 0] [])) #v[57, 39, 55]
    (.letOp (n := 63) (.pure (condOp 10)) #v[60]
    (.terminate (.condBr (Fin.last 63) ⟨.local 46, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (17, 60), (19, 61), (22, 22), (23, 23), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 26, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (17, 60), (19, 61), (22, 22), (23, 23), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 90) (movR64R64Effect (π.pc code 90) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movR64R64Effect (π.pc code 90) 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 91) (cmpMREffect (π.pc code 91) 4 32 3 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 4] []) (.flag .ZF)) #v[3, 4]
    (.letOp (n := 58) (.out (π.pc code 91) (cmpMREffect (π.pc code 91) 4 32 3 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.flag .SF) [.gpr 3, .gpr 4] []) (.flag .SF)) #v[3, 4]
    (.letOp (n := 59) (.out (π.pc code 91) (cmpMREffect (π.pc code 91) 4 32 3 (.sib 4 none 0 (.d8 0x14))) (EffectPart.reads (.flag .OF) [.gpr 3, .gpr 4] []) (.flag .OF)) #v[3, 4]
    (.letOp (n := 60) (.exec (π.pc code 91) (ForAllInputs (DataLoadPre (π.pc code 91) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 91) + BitVec.ofNat 64 4)) 4)) (cmpMREffect (π.pc code 91) 4 32 3 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 3, .gpr 4] [])) #v[3, 4]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 85) (movR64M64Effect (π.pc code 85) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 85) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 85) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 86) (movR32R32Effect (π.pc code 86) 3 6 14) (EffectPart.reads (.reg (.gpr 6)) [.gpr 14] []) (.reg (.gpr 6))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (movR32R32Effect (π.pc code 86) 3 6 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 87) (movR32R32Effect (π.pc code 87) 2 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (movR32R32Effect (π.pc code 87) 2 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 88) (movR32R32Effect (π.pc code 88) 2 5 3) (EffectPart.reads (.reg (.gpr 5)) [.gpr 3] []) (.reg (.gpr 5))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (movR32R32Effect (π.pc code 88) 2 5 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 89) (callEffect (fun _ => (π.sym "forward")) (π.pc code 90)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 89) (ForAllInputs (DataPushPre (π.pc code 89))) (callEffect (fun _ => (π.sym "forward")) (π.pc code 90)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 90⟩) #v[]
    (.terminate (.call ⟨.fn "forward", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 63), (5, 61), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 24, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (movR64R64Effect (π.pc code 83) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR64R64Effect (π.pc code 83) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 84) (movR32R32Effect (π.pc code 84) 3 14 15) (EffectPart.reads (.reg (.gpr 14)) [.gpr 15] []) (.reg (.gpr 14))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR32R32Effect (π.pc code 84) 3 14 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 0), (1, 1), (3, 55), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 80) (leaR64Effect (π.pc code 80) 0 (.base 3 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (leaR64Effect (π.pc code 80) 0 (.base 3 (.d8 0x1))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 81) (cmpMREffect (π.pc code 81) 5 64 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 4] []) (.flag .ZF)) #v[55, 4]
    (.letOp (n := 58) (.exec (π.pc code 81) (ForAllInputs (DataLoadPre (π.pc code 81) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 81) + BitVec.ofNat 64 5)) 8)) (cmpMREffect (π.pc code 81) 5 64 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 32, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 22, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 78) (cmpMImm8Effect (π.pc code 78) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 78) (ForAllInputs (DataLoadPre (π.pc code 78) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 78) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 78) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 43, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (movR64M64Effect (π.pc code 76) 7 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 76) (ForAllInputs (DataLoadPre (π.pc code 76) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 76) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 76) 7 (.rip (π.rel32 code 5))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 77) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 78)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 77) (ForAllInputs (DataPushPre (π.pc code 77))) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 78)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 78⟩) #v[]
    (.terminate (.call ⟨.fn "fflush", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 20, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (movR64R64Effect (π.pc code 72) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (movR64R64Effect (π.pc code 72) 6 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 73) (movR32Imm32Effect (π.pc code 73) 5 7 0x41309d) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (movR32Imm32Effect (π.pc code 73) 5 7 0x41309d) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 74) (xorR32R32Effect (π.pc code 74) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (xorR32R32Effect (π.pc code 74) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 75) (callEffect (fun _ => (π.sym "printf")) (π.pc code 76)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 75) (ForAllInputs (DataPushPre (π.pc code 75))) (callEffect (fun _ => (π.sym "printf")) (π.pc code 76)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 76⟩) #v[]
    (.terminate (.call ⟨.fn "printf", RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (subR32Imm8Effect (π.pc code 69) 3 0 0x9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (subR32Imm8Effect (π.pc code 69) 3 0 0x9) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 70) (cmpR32Imm8Effect (π.pc code 70) 3 0 0x4) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 70) (cmpR32Imm8Effect (π.pc code 70) 3 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (cmpR32Imm8Effect (π.pc code 70) 3 0 0x4) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 19, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 18, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (leaR32Effect (π.pc code 66) 3 2 (.base 0 (.d8 0xe0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (leaR32Effect (π.pc code 66) 3 2 (.base 0 (.d8 0xe0))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 67) (cmpR32Imm8Effect (π.pc code 67) 3 2 0x5e) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 67) (cmpR32Imm8Effect (π.pc code 67) 3 2 0x5e) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (cmpR32Imm8Effect (π.pc code 67) 3 2 0x5e) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 6)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (cmpM8Imm8Effect (π.pc code 64) 6 (.sib 12 none 0 (.d8 0x1)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 64) (ForAllInputs (DataLoadPre (π.pc code 64) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x1)) s ((π.pc code 64) + BitVec.ofNat 64 6)) 1)) (cmpM8Imm8Effect (π.pc code 64) 6 (.sib 12 none 0 (.d8 0x1)) 0x0) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (movzxR32M8Effect (π.pc code 61) 5 0 (.sib 12 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 61) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 61) 5 0 (.sib 12 none 0 .none)) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 62) (testR8R8Effect (π.pc code 62) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (testR8R8Effect (π.pc code 62) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 19, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 15, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (testR64R64Effect (π.pc code 59) 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (testR64R64Effect (π.pc code 59) 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (cmpR32Imm8Effect (π.pc code 57) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (cmpR32Imm8Effect (π.pc code 57) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 42, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (xorR32R32Effect (π.pc code 52) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (xorR32R32Effect (π.pc code 52) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 53) (leaR64Effect (π.pc code 53) 2 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (leaR64Effect (π.pc code 53) 2 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 54) (movR32Imm32Effect (π.pc code 54) 5 6 0x413077) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR32Imm32Effect (π.pc code 54) 5 6 0x413077) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 55) (movR64R64Effect (π.pc code 55) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 62) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR64R64Effect (π.pc code 55) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 63) (.out (π.pc code 56) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 57)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 56) (ForAllInputs (DataPushPre (π.pc code 56))) (callEffect (fun _ => (π.sym "sscanf")) (π.pc code 57)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 57⟩) #v[]
    (.terminate (.call ⟨.fn "sscanf", RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movR64M64Effect (π.pc code 48) 2 (.base 13 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 48) 2 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 49) (movR64M64Effect (π.pc code 49) 12 (.sib 2 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 12)) [.gpr 2, .gpr 0] []) (.reg (.gpr 12))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 49) (ForAllInputs (DataLoadPre (π.pc code 49) (fun s => AddrMode.addr (.sib 2 (some 0) 0 .none) s ((π.pc code 49) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 49) 12 (.sib 2 (some 0) 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 50) (cmpR32Imm8Effect (π.pc code 50) 4 14 0x1) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (cmpR32Imm8Effect (π.pc code 50) 4 14 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (movsxdR64R32Effect (π.pc code 46) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (movsxdR64R32Effect (π.pc code 46) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 47) (shlR64Effect (π.pc code 47) 4 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (shlR64Effect (π.pc code 47) 4 0 3) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (cmpR32Imm8Effect (π.pc code 44) 4 15 0x1) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (cmpR32Imm8Effect (π.pc code 44) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (movR64M64Effect (π.pc code 42) 0 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 42) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 42) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 43) (movR32M32Effect (π.pc code 43) 15 (.sib 0 (some 3) 2 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0, .gpr 3] []) (.reg (.gpr 15))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.sib 0 (some 3) 2 (.d8 0x4)) s ((π.pc code 43) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 43) 15 (.sib 0 (some 3) 2 (.d8 0x4))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (subR32Imm8Effect (π.pc code 35) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (subR32Imm8Effect (π.pc code 35) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 36) (ForAllInputs (DataStorePre (π.pc code 36) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 36) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 36) (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 37) (xorR32R32Effect (π.pc code 37) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (xorR32R32Effect (π.pc code 37) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x14)) s ((π.pc code 38) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 38) 0 (.sib 4 none 0 (.d8 0x14))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 61) (.out (π.pc code 39) (movsxdR64R32Effect (π.pc code 39) 3 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movsxdR64R32Effect (π.pc code 39) 3 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 63) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 40) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 40) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 61), (1, 1), (3, 58), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movR64M64Effect (π.pc code 31) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 31) (ForAllInputs (DataLoadPre (π.pc code 31) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 31) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 31) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 32) (movR32M32Effect (π.pc code 32) 14 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 1] []) (.reg (.gpr 14))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 32) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 32) 14 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 33) (testR32R32Effect (π.pc code 33) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 60) (.out (π.pc code 33) (testR32R32Effect (π.pc code 33) 2 5 5) (EffectPart.reads (.flag .SF) [.gpr 5, .gpr 5] []) (.flag .SF)) #v[5, 5]
    (.letOp (n := 61) (.out (π.pc code 33) (testR32R32Effect (π.pc code 33) 2 5 5) (EffectPart.reads (.flag .OF) [.gpr 5, .gpr 5] []) (.flag .OF)) #v[5, 5]
    (.letOp (n := 62) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (testR32R32Effect (π.pc code 33) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 63) (.pure (condOp 14)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 49, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR32M32LowEffect (π.pc code 28) 0 (.sib 4 none 0 (.d8 0x3c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 28) (ForAllInputs (DataLoadPre (π.pc code 28) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3c)) s ((π.pc code 28) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 28) 0 (.sib 4 none 0 (.d8 0x3c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 29) (testR32R32Effect (π.pc code 29) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.out (π.pc code 29) (testR32R32Effect (π.pc code 29) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 59) (.out (π.pc code 29) (testR32R32Effect (π.pc code 29) 2 0 0) (EffectPart.reads (.flag .OF) [.gpr 0, .gpr 0] []) (.flag .OF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (testR32R32Effect (π.pc code 29) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 14)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 51, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 5, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (leaR64Effect (π.pc code 20) 9 (.sib 4 none 0 (.d8 0x3c))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR64Effect (π.pc code 20) 9 (.sib 4 none 0 (.d8 0x3c))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 21) (xorR32R32Effect (π.pc code 21) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (xorR32R32Effect (π.pc code 21) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 23) (movR64R64Effect (π.pc code 23) 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (movR64R64Effect (π.pc code 23) 8 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 24) (movR32Imm32Effect (π.pc code 24) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR32Imm32Effect (π.pc code 24) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 25) (movR64R64Effect (π.pc code 25) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 66) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR64R64Effect (π.pc code 25) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 67) (.exec (π.pc code 26) (ForAllInputs (DataStorePre (π.pc code 26) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 26) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 26) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 68) (.out (π.pc code 27) (callEffect (fun _ => (π.sym "encode")) (π.pc code 28)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 27) (ForAllInputs (DataPushPre (π.pc code 27))) (callEffect (fun _ => (π.sym "encode")) (π.pc code 28)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.const ⟨64, π.pc code 28⟩) #v[]
    (.terminate (.call ⟨.fn "encode", RegMap.args [(0, 0), (1, 57), (2, 63), (3, 3), (4, 68), (5, 5), (6, 59), (7, 65), (8, 61), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 70) })))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (leaR64Effect (π.pc code 18) 7 (.abs (some 0) 2 0xc)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (leaR64Effect (π.pc code 18) 7 (.abs (some 0) 2 0xc)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 3 1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 1] []) (.reg (.gpr 3))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 3 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 10) (subR64Imm8Effect (π.pc code 10) 4 0x58) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (subR64Imm8Effect (π.pc code 10) 4 0x58) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 11) (testR64R64Effect (π.pc code 11) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 60) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (testR64R64Effect (π.pc code 11) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 61) (.out (π.pc code 12) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 12) 4 3 0)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 3))) #v[55, 0, 59]
    (.letOp (n := 62) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 12) 4 3 0)) (Reg.operands [.gpr 3, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[55, 0, 59]
    (.letOp (n := 63) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 13) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 13) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 57]
    (.letOp (n := 64) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 14) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 14) 2 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 57]
    (.letOp (n := 65) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 7 3) (Reg.operands [.gpr 3] [])) #v[61]
    (.letOp (n := 67) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x3c)) s ((π.pc code 16) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 16) 8 (.sib 4 none 0 (.d8 0x3c)) 0x0) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 68) (.out (π.pc code 17) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 18)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 69) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 18)) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 70) (.const ⟨64, π.pc code 18⟩) #v[]
    (.terminate (.call ⟨.fn "strlen", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 61), (4, 68), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 70) })))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32Imm32Effect (π.pc code 1) 5 0 0x41300f) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 0 0x41300f) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 13 6) (EffectPart.reads (.reg (.gpr 13)) [.gpr 6] []) (.reg (.gpr 13))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 13 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (movR32R32Effect (π.pc code 7) 3 5 8) (EffectPart.reads (.reg (.gpr 5)) [.gpr 8] []) (.reg (.gpr 5))) #v[8]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR32R32Effect (π.pc code 7) 3 5 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 71) (.out (π.pc code 8) (pushR64Effect (π.pc code 8) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (pushR64Effect (π.pc code 8) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 71), (5, 69), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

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
    (.node (b42 π) .nil .nil) .nil)) (.node (b14 π) (.node (b22 π) (.node (b38 π) .nil .nil) .nil)
    (.node (b30 π) (.node (b46 π) .nil .nil) .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"generate", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x405130 : Nat := 0
noncomputable abbrev block_0x405145 : Nat := 1
noncomputable abbrev block_0x40516d : Nat := 2
noncomputable abbrev block_0x40517a : Nat := 3
noncomputable abbrev block_0x405199 : Nat := 4
noncomputable abbrev block_0x4051a5 : Nat := 5
noncomputable abbrev block_0x4051b5 : Nat := 6
noncomputable abbrev block_0x4051d8 : Nat := 7
noncomputable abbrev block_0x4051e2 : Nat := 8
noncomputable abbrev block_0x4051ec : Nat := 9
noncomputable abbrev block_0x4051f3 : Nat := 10
noncomputable abbrev block_0x405205 : Nat := 11
noncomputable abbrev block_0x405219 : Nat := 12
noncomputable abbrev block_0x405222 : Nat := 13
noncomputable abbrev block_0x405227 : Nat := 14
noncomputable abbrev block_0x405230 : Nat := 15
noncomputable abbrev block_0x405238 : Nat := 16
noncomputable abbrev block_0x405240 : Nat := 17
noncomputable abbrev block_0x405248 : Nat := 18
noncomputable abbrev block_0x405257 : Nat := 19
noncomputable abbrev block_0x405263 : Nat := 20
noncomputable abbrev block_0x40526e : Nat := 21
noncomputable abbrev block_0x40527d : Nat := 22
noncomputable abbrev block_0x405283 : Nat := 23
noncomputable abbrev block_0x405294 : Nat := 24
noncomputable abbrev block_0x4052a1 : Nat := 25
noncomputable abbrev block_0x4052b4 : Nat := 26
noncomputable abbrev block_0x4052ba : Nat := 27
noncomputable abbrev block_0x4052c9 : Nat := 28
noncomputable abbrev block_0x4052e0 : Nat := 29
noncomputable abbrev block_0x4052fc : Nat := 30
noncomputable abbrev block_0x405306 : Nat := 31
noncomputable abbrev block_0x405310 : Nat := 32
noncomputable abbrev block_0x40531a : Nat := 33
noncomputable abbrev block_0x40531e : Nat := 34
noncomputable abbrev block_0x40532a : Nat := 35
noncomputable abbrev block_0x405360 : Nat := 36
noncomputable abbrev block_0x40538d : Nat := 37
noncomputable abbrev block_0x4053a8 : Nat := 38
noncomputable abbrev block_0x4053af : Nat := 39
noncomputable abbrev block_0x4053b3 : Nat := 40
noncomputable abbrev block_0x4053c7 : Nat := 41
noncomputable abbrev block_0x4053d0 : Nat := 42
noncomputable abbrev block_0x4053e8 : Nat := 43
noncomputable abbrev block_0x4053f4 : Nat := 44
noncomputable abbrev block_0x405431 : Nat := 45
noncomputable abbrev block_0x405440 : Nat := 46
noncomputable abbrev block_0x40544a : Nat := 47
noncomputable abbrev block_0x405458 : Nat := 48
noncomputable abbrev block_0x405462 : Nat := 49
noncomputable abbrev block_0x40546c : Nat := 50
noncomputable abbrev block_0x405471 : Nat := 51
noncomputable abbrev block_0x40548c : Nat := 52
noncomputable abbrev block_0x405496 : Nat := 53

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 54 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 54 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.generate
