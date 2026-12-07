/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Andnps
import X86Proofs.Lift.Generated.Footprints.Andps
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cmpss
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Cvtsd2ss
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Orps
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Unpcklps
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.main

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x81, 0xEC, 0x98, 0x03, 0x00,
    0x00, 0x83, 0xFF, 0x01, 0x0F, 0x8E, 0x6D, 0x03, 0x00, 0x00, 0x48, 0x8B, 0x46, 0x08, 0x48, 0x89,
    0x44, 0x24, 0x28, 0x83, 0xFF, 0x02, 0x0F, 0x84, 0xB2, 0x02, 0x00, 0x00, 0x89, 0xF8, 0xC7, 0x04,
    0x24, 0x66, 0x66, 0x66, 0x3F, 0x49, 0x89, 0xF7, 0x45, 0x31, 0xED, 0xD1, 0xE8, 0x41, 0xBC, 0x00,
    0x01, 0x00, 0x00, 0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00, 0x8D, 0x58, 0xFF, 0x8D,
    0x47, 0xFD, 0x48, 0xC7, 0x44, 0x24, 0x08, 0xED, 0x30, 0x41, 0x00, 0xD1, 0xE8, 0x48, 0xC1, 0xE3,
    0x04, 0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x44, 0x24, 0x04, 0x00, 0x00,
    0x80, 0x3F, 0x48, 0xC1, 0xE0, 0x04, 0x48, 0x01, 0xF3, 0x48, 0xC7, 0x44, 0x24, 0x10, 0xF6, 0x30,
    0x41, 0x00, 0x48, 0x8D, 0x6C, 0x06, 0x10, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x49, 0x39, 0xDF, 0x0F, 0x84, 0xEE, 0x02, 0x00, 0x00, 0x4D, 0x8B, 0x77, 0x10, 0x41, 0x80, 0x3E,
    0x2D, 0x0F, 0x85, 0xE0, 0x02, 0x00, 0x00, 0x4C, 0x89, 0xF7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48,
    0x83, 0xF8, 0x02, 0x0F, 0x85, 0xCE, 0x02, 0x00, 0x00, 0x41, 0x0F, 0xB6, 0x46, 0x01, 0x83, 0xE8,
    0x69, 0x3C, 0x11, 0x0F, 0x87, 0xBE, 0x02, 0x00, 0x00, 0x0F, 0xB6, 0xC0, 0xFF, 0x24, 0xC5, 0x00,
    0x34, 0x41, 0x00, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0x49, 0x8B, 0x47, 0x18, 0x48, 0x89, 0x44, 0x24,
    0x10, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x40, 0x00,
    0x49, 0x83, 0xC7, 0x10, 0x49, 0x39, 0xEF, 0x75, 0x97, 0x4D, 0x85, 0xED, 0x0F, 0x84, 0x5E, 0x02,
    0x00, 0x00, 0xF3, 0x0F, 0x10, 0x44, 0x24, 0x04, 0x66, 0x0F, 0xEF, 0xD2, 0xF3, 0x0F, 0x10, 0x3C,
    0x24, 0x0F, 0x28, 0xC8, 0x0F, 0x28, 0xE8, 0xF3, 0x0F, 0xC2, 0xCA, 0x05, 0x66, 0x0F, 0xEF, 0xD2,
    0x0F, 0x54, 0xE9, 0x0F, 0x55, 0xCA, 0x0F, 0x28, 0xC5, 0x0F, 0x56, 0xC1, 0x66, 0x0F, 0xEF, 0xC9,
    0x0F, 0x2F, 0xCF, 0x77, 0x09, 0x0F, 0x2F, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x76, 0x07, 0xC7, 0x04,
    0x24, 0x66, 0x66, 0x66, 0x3F, 0xF3, 0x0F, 0x10, 0x14, 0x24, 0x0F, 0x28, 0xF0, 0x48, 0x8B, 0x74,
    0x24, 0x28, 0x48, 0x8D, 0x5C, 0x24, 0x50, 0x48, 0x89, 0xDF, 0x0F, 0x14, 0xF2, 0x66, 0x49, 0x0F,
    0x7E, 0xF6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x8B, 0x44, 0x24, 0x68, 0x45, 0x85, 0xE4, 0x0F, 0x8F,
    0xB7, 0x01, 0x00, 0x00, 0x41, 0x89, 0xC4, 0x48, 0x8B, 0x74, 0x24, 0x10, 0x8B, 0x54, 0x24, 0x64,
    0x48, 0x8D, 0xAC, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x63, 0x44, 0x24, 0x64, 0x4C, 0x89, 0x6C, 0x24, 0x48, 0x4C, 0x89, 0x74, 0x24, 0x40, 0x48,
    0x8D, 0x3C, 0xC5, 0x00, 0x00, 0x00, 0x00, 0x89, 0x44, 0x24, 0x30, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x7C, 0x24, 0x08, 0xBE, 0xED, 0x30, 0x41, 0x00, 0x49, 0x89, 0xC5, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x85, 0xC0, 0x0F, 0x84, 0x6F, 0x01, 0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x08, 0xBE,
    0x04, 0x31, 0x41, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x0F, 0x85, 0x8E, 0x01, 0x00,
    0x00, 0x4C, 0x8B, 0x44, 0x24, 0x20, 0x48, 0x8B, 0x4C, 0x24, 0x18, 0x48, 0x89, 0xDF, 0x45, 0x89,
    0xE1, 0x48, 0x8D, 0x54, 0x24, 0x30, 0x48, 0x89, 0xEE, 0x4C, 0x89, 0x6C, 0x24, 0x38, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x38, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xEF,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x81, 0xC4,
    0x98, 0x03, 0x00, 0x00, 0x31, 0xC0, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F,
    0xC3, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x47, 0x18, 0x48, 0x89, 0x44, 0x24,
    0x20, 0xE9, 0xAA, 0xFE, 0xFF, 0xFF, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x49, 0x8B, 0x7F, 0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xDB, 0xF2, 0x0F, 0x5A,
    0xD8, 0xF3, 0x0F, 0x11, 0x5C, 0x24, 0x04, 0xE9, 0x84, 0xFE, 0xFF, 0xFF, 0x0F, 0x1F, 0x40, 0x00,
    0x49, 0x8B, 0x7F, 0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x63, 0xE8, 0xE9, 0x6F, 0xFE, 0xFF,
    0xFF, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x7F, 0x18, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x66, 0x0F, 0xEF, 0xE4, 0xF2, 0x0F, 0x5A, 0xE0, 0xF3, 0x0F, 0x11, 0x24, 0x24, 0xE9, 0x4D,
    0xFE, 0xFF, 0xFF, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0x49, 0x8B, 0x7F, 0x18, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x41, 0x89, 0xC4, 0xE9, 0x37, 0xFE, 0xFF, 0xFF, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0x49, 0x8B, 0x47, 0x18, 0x48, 0x89, 0x44, 0x24, 0x08, 0xE9, 0x22, 0xFE, 0xFF, 0xFF, 0x66, 0x90,
    0x49, 0x8B, 0x47, 0x18, 0x48, 0x89, 0x44, 0x24, 0x18, 0xE9, 0x12, 0xFE, 0xFF, 0xFF, 0x31, 0xFF,
    0x48, 0x8D, 0x5C, 0x24, 0x50, 0x41, 0xBC, 0x00, 0x01, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x74, 0x24, 0x28, 0x48, 0x89, 0xDF, 0x41, 0x89, 0xC5, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x31, 0xD2, 0x31, 0xC9, 0x8B, 0x44, 0x24, 0x68, 0x48, 0x89, 0x54, 0x24, 0x20, 0x4C, 0x8B, 0x35,
    0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x44, 0x24, 0x08, 0xED, 0x30, 0x41, 0x00, 0x48, 0x89, 0x4C,
    0x24, 0x18, 0x48, 0xC7, 0x44, 0x24, 0x10, 0xF6, 0x30, 0x41, 0x00, 0x41, 0x39, 0xC4, 0x0F, 0x8E,
    0x43, 0xFE, 0xFF, 0xFF, 0xE9, 0x3B, 0xFE, 0xFF, 0xFF, 0x48, 0x8B, 0x4C, 0x24, 0x18, 0x48, 0x89,
    0xDF, 0x48, 0x8D, 0x54, 0x24, 0x30, 0x45, 0x89, 0xE0, 0x48, 0x89, 0xEE, 0x4C, 0x89, 0x6C, 0x24,
    0x38, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x7C, 0x24, 0x38, 0xE9, 0xA8, 0xFE, 0xFF, 0xFF,
    0x31, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0xC5, 0xE9, 0x93, 0xFD, 0xFF, 0xFF, 0x48,
    0x8B, 0x54, 0x24, 0x08, 0x48, 0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xBE, 0x09, 0x31, 0x41, 0x00,
    0x31, 0xC0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x31,
    0xED]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 2), (0x8, 1), (0x9, 1), (0xa, 7), (0x11, 3),
    (0x14, 6), (0x1a, 4), (0x1e, 5), (0x23, 3), (0x26, 6), (0x2c, 2), (0x2e, 7), (0x35, 3),
    (0x38, 3), (0x3b, 2), (0x3d, 6), (0x43, 9), (0x4c, 3), (0x4f, 3), (0x52, 9), (0x5b, 2),
    (0x5d, 4), (0x61, 9), (0x6a, 8), (0x72, 4), (0x76, 3), (0x79, 9), (0x82, 5), (0x87, 9),
    (0x90, 3), (0x93, 6), (0x99, 4), (0x9d, 4), (0xa1, 6), (0xa7, 3), (0xaa, 5), (0xaf, 4),
    (0xb3, 6), (0xb9, 5), (0xbe, 3), (0xc1, 2), (0xc3, 6), (0xc9, 3), (0xcc, 7), (0xd8, 4),
    (0xdc, 5), (0xe1, 11), (0xec, 4), (0xf0, 4), (0xf4, 3), (0xf7, 2), (0xf9, 3), (0xfc, 6),
    (0x102, 6), (0x108, 4), (0x10c, 5), (0x111, 3), (0x114, 3), (0x117, 5), (0x11c, 4), (0x120, 3),
    (0x123, 3), (0x126, 3), (0x129, 3), (0x12c, 4), (0x130, 3), (0x133, 2), (0x135, 7), (0x13c, 2),
    (0x13e, 7), (0x145, 5), (0x14a, 3), (0x14d, 5), (0x152, 5), (0x157, 3), (0x15a, 3), (0x15d, 5),
    (0x162, 5), (0x167, 4), (0x16b, 3), (0x16e, 6), (0x174, 3), (0x177, 5), (0x17c, 4), (0x180, 8),
    (0x188, 3), (0x18b, 5), (0x190, 5), (0x195, 5), (0x19a, 5), (0x19f, 8), (0x1a7, 4), (0x1ab, 5),
    (0x1b0, 5), (0x1b5, 5), (0x1ba, 3), (0x1bd, 5), (0x1c2, 2), (0x1c4, 6), (0x1ca, 5), (0x1cf, 5),
    (0x1d4, 5), (0x1d9, 2), (0x1db, 6), (0x1e1, 5), (0x1e6, 5), (0x1eb, 3), (0x1ee, 3), (0x1f1, 5),
    (0x1f6, 3), (0x1f9, 5), (0x1fe, 5), (0x203, 5), (0x208, 5), (0x20d, 3), (0x210, 5), (0x215, 3),
    (0x218, 5), (0x21d, 7), (0x224, 2), (0x226, 1), (0x227, 1), (0x228, 2), (0x22a, 2), (0x22c, 2),
    (0x22e, 2), (0x230, 1), (0x238, 4), (0x23c, 5), (0x241, 5), (0x250, 4), (0x254, 5), (0x259, 4),
    (0x25d, 4), (0x261, 6), (0x267, 5), (0x270, 4), (0x274, 5), (0x279, 3), (0x27c, 5), (0x288, 4),
    (0x28c, 5), (0x291, 4), (0x295, 4), (0x299, 5), (0x29e, 5), (0x2a8, 4), (0x2ac, 5), (0x2b1, 3),
    (0x2b4, 5), (0x2c0, 4), (0x2c4, 5), (0x2c9, 5), (0x2d0, 4), (0x2d4, 5), (0x2d9, 5), (0x2de, 2),
    (0x2e0, 5), (0x2e5, 6), (0x2eb, 5), (0x2f0, 5), (0x2f5, 3), (0x2f8, 3), (0x2fb, 5), (0x300, 2),
    (0x302, 2), (0x304, 4), (0x308, 5), (0x30d, 7), (0x314, 9), (0x31d, 5), (0x322, 9), (0x32b, 3),
    (0x32e, 6), (0x334, 5), (0x339, 5), (0x33e, 3), (0x341, 5), (0x346, 3), (0x349, 3), (0x34c, 5),
    (0x351, 5), (0x356, 5), (0x35b, 5), (0x360, 2), (0x362, 5), (0x367, 3), (0x36a, 5), (0x36f, 5),
    (0x374, 7), (0x37b, 5), (0x380, 2), (0x382, 5), (0x387, 2), (0x389, 5), (0x38e, 3)]
  relocs := [⟨0xab, .plt32, "strlen", (-4)⟩, ⟨0x138, .pc32, ".rodata", 1948⟩,
    ⟨0x163, .plt32, "build_transformer", (-4)⟩, ⟨0x18c, .plt32, "build_tokenizer", (-4)⟩,
    ⟨0x1ac, .plt32, "malloc", (-4)⟩, ⟨0x1be, .plt32, "strcmp", (-4)⟩,
    ⟨0x1d5, .plt32, "strcmp", (-4)⟩, ⟨0x1ff, .plt32, "chat", (-4)⟩, ⟨0x209, .plt32, "free", (-4)⟩,
    ⟨0x211, .plt32, "free_tokenizer", (-4)⟩, ⟨0x219, .plt32, "free_transformer", (-4)⟩,
    ⟨0x255, .plt32, "atof", (-4)⟩, ⟨0x275, .plt32, "atoi", (-4)⟩, ⟨0x28d, .plt32, "atof", (-4)⟩,
    ⟨0x2ad, .plt32, "atoi", (-4)⟩, ⟨0x2ec, .plt32, "time", (-4)⟩,
    ⟨0x2fc, .plt32, "build_transformer", (-4)⟩, ⟨0x310, .pc32, ".rodata", 1964⟩,
    ⟨0x352, .plt32, "generate", (-4)⟩, ⟨0x363, .plt32, "time", (-4)⟩,
    ⟨0x377, .pc32, "stderr", (-4)⟩, ⟨0x383, .plt32, "fprintf", (-4)⟩,
    ⟨0x38a, .plt32, "error_usage", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0x11 (.node 0x35 (.node 0x87 (.node 0x120
    (.node 0x22c .nil .nil) (.node 0x36f .nil .nil)) (.node 0x1ab (.node 0x2de .nil .nil) .nil))
    (.node 0xd8 (.node 0x15d (.node 0x288 .nil .nil) .nil) (.node 0x1f1
    (.node 0x32b .nil .nil) .nil))) (.node 0x5b (.node 0xaf (.node 0x13c
    (.node 0x259 .nil .nil) .nil) (.node 0x1cf (.node 0x300 .nil .nil) .nil)) (.node 0xfc
    (.node 0x180 (.node 0x2b1 .nil .nil) .nil) (.node 0x215 (.node 0x34c .nil .nil) .nil))))
    (.node 0x23 (.node 0x43 (.node 0x9d (.node 0x12c (.node 0x23c .nil .nil)
    (.node 0x382 .nil .nil)) (.node 0x1bd (.node 0x2f0 .nil .nil) .nil)) (.node 0xf0 (.node 0x16e
    (.node 0x299 .nil .nil) .nil) (.node 0x203 (.node 0x33e .nil .nil) .nil))) (.node 0x72
    (.node 0xc1 (.node 0x14d (.node 0x270 .nil .nil) .nil) (.node 0x1e1
    (.node 0x30d .nil .nil) .nil)) (.node 0x111 (.node 0x195 (.node 0x2c9 .nil .nil) .nil)
    (.node 0x226 (.node 0x360 .nil .nil) .nil))))) (.node 0x9 (.node 0x1a (.node 0x3b (.node 0x93
    (.node 0x126 (.node 0x230 .nil .nil) (.node 0x37b .nil .nil)) (.node 0x1b5
    (.node 0x2e5 .nil .nil) .nil)) (.node 0xe1 (.node 0x167 (.node 0x291 .nil .nil) .nil)
    (.node 0x1f9 (.node 0x334 .nil .nil) .nil))) (.node 0x61 (.node 0xb9 (.node 0x145
    (.node 0x261 .nil .nil) .nil) (.node 0x1d9 (.node 0x304 .nil .nil) .nil)) (.node 0x108
    (.node 0x18b (.node 0x2c0 .nil .nil) .nil) (.node 0x21d (.node 0x356 .nil .nil) .nil))))
    (.node 0x2c (.node 0x4f (.node 0xa7 (.node 0x133 (.node 0x250 .nil .nil)
    (.node 0x389 .nil .nil)) (.node 0x1c4 (.node 0x2f8 .nil .nil) .nil)) (.node 0xf7 (.node 0x177
    (.node 0x2a8 .nil .nil) .nil) (.node 0x20d (.node 0x346 .nil .nil) .nil))) (.node 0x79
    (.node 0xc9 (.node 0x157 (.node 0x279 .nil .nil) .nil) (.node 0x1eb
    (.node 0x31d .nil .nil) .nil)) (.node 0x117 (.node 0x19f (.node 0x2d4 .nil .nil) .nil)
    (.node 0x228 (.node 0x367 .nil .nil) .nil)))))) (.node 0x4 (.node 0x8 (.node 0x14 (.node 0x38
    (.node 0x90 (.node 0x123 (.node 0x22e .nil .nil) (.node 0x374 .nil .nil)) (.node 0x1b0
    (.node 0x2e0 .nil .nil) .nil)) (.node 0xdc (.node 0x162 (.node 0x28c .nil .nil) .nil)
    (.node 0x1f6 (.node 0x32e .nil .nil) .nil))) (.node 0x5d (.node 0xb3 (.node 0x13e
    (.node 0x25d .nil .nil) .nil) (.node 0x1d4 (.node 0x302 .nil .nil) .nil)) (.node 0x102
    (.node 0x188 (.node 0x2b4 .nil .nil) .nil) (.node 0x218 (.node 0x351 .nil .nil) .nil))))
    (.node 0x26 (.node 0x4c (.node 0xa1 (.node 0x130 (.node 0x241 .nil .nil)
    (.node 0x387 .nil .nil)) (.node 0x1c2 (.node 0x2f5 .nil .nil) .nil)) (.node 0xf4 (.node 0x174
    (.node 0x29e .nil .nil) .nil) (.node 0x208 (.node 0x341 .nil .nil) .nil))) (.node 0x76
    (.node 0xc3 (.node 0x152 (.node 0x274 .nil .nil) .nil) (.node 0x1e6
    (.node 0x314 .nil .nil) .nil)) (.node 0x114 (.node 0x19a (.node 0x2d0 .nil .nil) .nil)
    (.node 0x227 (.node 0x362 .nil .nil) .nil))))) (.node 0xa (.node 0x1e (.node 0x3d (.node 0x99
    (.node 0x129 (.node 0x238 .nil .nil) (.node 0x380 .nil .nil)) (.node 0x1ba
    (.node 0x2eb .nil .nil) .nil)) (.node 0xec (.node 0x16b (.node 0x295 .nil .nil) .nil)
    (.node 0x1fe (.node 0x339 .nil .nil) .nil))) (.node 0x6a (.node 0xbe (.node 0x14a
    (.node 0x267 .nil .nil) .nil) (.node 0x1db (.node 0x308 .nil .nil) .nil)) (.node 0x10c
    (.node 0x190 (.node 0x2c4 .nil .nil) .nil) (.node 0x224 (.node 0x35b .nil .nil) .nil))))
    (.node 0x2e (.node 0x52 (.node 0xaa (.node 0x135 (.node 0x254 .nil .nil)
    (.node 0x38e .nil .nil)) (.node 0x1ca (.node 0x2fb .nil .nil) .nil)) (.node 0xf9 (.node 0x17c
    (.node 0x2ac .nil .nil) .nil) (.node 0x210 (.node 0x349 .nil .nil) .nil))) (.node 0x82
    (.node 0xcc (.node 0x15a (.node 0x27c .nil .nil) .nil) (.node 0x1ee
    (.node 0x322 .nil .nil) .nil)) (.node 0x11c (.node 0x1a7 (.node 0x2d9 .nil .nil) .nil)
    (.node 0x22a (.node 0x36a .nil .nil) .nil)))))))
  firsts := (.node 0x0 (.node 0x9 (.node 0x17 (.node 0x27 (.node 0x48 (.node 0x82 .nil .nil)
    (.node 0xb2 .nil .nil)) (.node 0x66 (.node 0x97 .nil .nil) .nil)) (.node 0x33 (.node 0x55
    (.node 0x8d .nil .nil) (.node 0xbf .nil .nil)) (.node 0x74 (.node 0xa3 .nil .nil) .nil)))
    (.node 0x22 (.node 0x2d (.node 0x51 (.node 0x87 .nil .nil) (.node 0xbb .nil .nil)) (.node 0x6b
    (.node 0x9c .nil .nil) .nil)) (.node 0x38 (.node 0x60 (.node 0x91 .nil .nil)
    (.node 0xc6 .nil .nil)) (.node 0x77 (.node 0xaf .nil .nil) .nil)))) (.node 0xd (.node 0x20
    (.node 0x29 (.node 0x49 (.node 0x85 .nil .nil) (.node 0xb9 .nil .nil)) (.node 0x69
    (.node 0x99 .nil .nil) .nil)) (.node 0x36 (.node 0x5a (.node 0x8f .nil .nil)
    (.node 0xc4 .nil .nil)) (.node 0x75 (.node 0xa7 .nil .nil) .nil))) (.node 0x25 (.node 0x2f
    (.node 0x54 (.node 0x8b .nil .nil) (.node 0xbd .nil .nil)) (.node 0x73
    (.node 0x9f .nil .nil) .nil)) (.node 0x46 (.node 0x64 (.node 0x95 .nil .nil) .nil) (.node 0x79
    (.node 0xb1 .nil .nil) .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 4, 1] (.node [2, 1, 2, 1] (.node [2, 2, 1, 1, 2, 2, 1, 2, 1]
    (.node [2, 1] (.node [1] (.node [2, 1, 0] .nil .nil) (.node [2, 2, 2, 2, 2, 1, 3] .nil .nil))
    (.node [2, 2, 3] (.node [2, 0] .nil .nil) .nil)) (.node [2, 2, 1] (.node [2, 2, 2, 2, 3]
    (.node [2, 0] .nil .nil) (.node [2, 2, 2, 2, 3] .nil .nil)) (.node [3]
    (.node [2, 2, 2, 3] .nil .nil) .nil))) (.node [2, 2, 1] (.node [2, 2] (.node [2, 4, 1]
    (.node [2, 3, 1, 0] .nil .nil) (.node [2, 3] .nil .nil)) (.node [2, 2, 2, 2, 2, 2, 1, 3]
    (.node [2, 1, 0] .nil .nil) .nil)) (.node [2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 2, 4, 1]
    (.node [2, 2, 2, 3] (.node [2, 3, 1, 0] .nil .nil) (.node [1] .nil .nil)) (.node [2, 3]
    (.node [4, 1] .nil .nil) .nil)))) (.node [2, 1, 2, 2, 2, 2, 1, 2, 2, 1] (.node [2, 1]
    (.node [2, 2, 3, 1] (.node [2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 3] .nil .nil)
    (.node [2, 0] .nil .nil)) (.node [2, 1] (.node [2, 1, 0] .nil .nil) .nil)) (.node [2, 1]
    (.node [2, 1, 1, 2, 1, 3] (.node [2, 3] .nil .nil) (.node [2, 3] .nil .nil)) (.node [2, 3]
    (.node [2, 2, 2, 1, 2, 1, 1, 1] .nil .nil) .nil))) (.node [2, 3] (.node [2, 1, 1, 1]
    (.node [2] (.node [2, 3] .nil .nil) (.node [2, 0] .nil .nil)) (.node [2]
    (.node [2, 2, 2, 3] .nil .nil) .nil)) (.node [4, 1] (.node [2, 1]
    (.node [2, 3] .nil .nil) .nil) (.node [2, 2, 3, 3, 3, 3, 3, 3, 3]
    (.node [0] .nil .nil) .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0eff6 (.node 0x6dff81ffc0ffdf (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ddc0bf37 (.node 0x6dff81ffc0fffe .nil .nil) (.node 0x6dff81ffc0fe39 .nil .nil))
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0efff .nil .nil) .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff1b (.node 0x6dff81ffc0dfff .nil .nil) (.node 0x6dff81ffc0ff3a .nil .nil))
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0df3f .nil .nil) .nil))) (.node 0x6dff81ffc0bfff
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff1a (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0fc39
    (.node 0x6dff81ffc0fffe .nil .nil) .nil)) (.node 0x6dff818e40bf37 (.node 0x6dff81ffc0df3f
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x0 .nil .nil)) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff1b .nil .nil) .nil)))) (.node 0x6dff81ffc04fd6 (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ddc0bf37 (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff3b
    (.node 0x6dff81ffc0fffe .nil .nil) .nil)) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7e
    (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0bf18 .nil .nil) .nil))) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ef1b (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff818e409f37 .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ef77 .nil .nil) .nil)) (.node 0x6dff81ddc0bf37
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc00fd6
    (.node 0x6dff81ffc0ef1b .nil .nil) .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 198)

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 196) (xorR32R32Effect (π.pc code 196) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 196) (fun s => s.RIP = (π.pc code 196)) (xorR32R32Effect (π.pc code 196) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 197) (callEffect (fun _ => (π.sym "error_usage")) (π.pc code 198)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 197) (ForAllInputs (DataPushPre (π.pc code 197))) (callEffect (fun _ => (π.sym "error_usage")) (π.pc code 198)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 198⟩) #v[]
    (.terminate (.call ⟨.fn "error_usage", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 53, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 191) (movR64M64Effect (π.pc code 191) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 191) (ForAllInputs (DataLoadPre (π.pc code 191) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 191) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 191) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 192) (movR64M64Effect (π.pc code 192) 7 (.rip (π.rel32 code 20))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 192) (ForAllInputs (DataLoadPre (π.pc code 192) (fun s => AddrMode.addr (.rip (π.rel32 code 20)) s ((π.pc code 192) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 192) 7 (.rip (π.rel32 code 20))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 193) (movR32Imm32Effect (π.pc code 193) 5 6 0x413109) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 193) (fun s => s.RIP = (π.pc code 193)) (movR32Imm32Effect (π.pc code 193) 5 6 0x413109) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 194) (xorR32R32Effect (π.pc code 194) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 194) (fun s => s.RIP = (π.pc code 194)) (xorR32R32Effect (π.pc code 194) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 195) (callEffect (fun _ => (π.sym "fprintf")) (π.pc code 196)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 195) (ForAllInputs (DataPushPre (π.pc code 195))) (callEffect (fun _ => (π.sym "fprintf")) (π.pc code 196)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 196⟩) #v[]
    (.terminate (.call ⟨.fn "fprintf", RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 63), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 52, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 189) (movR32R32Effect (π.pc code 189) 3 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (movR32R32Effect (π.pc code 189) 3 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 187) (xorR32R32Effect (π.pc code 187) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 187) (fun s => s.RIP = (π.pc code 187)) (xorR32R32Effect (π.pc code 187) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 188) (callEffect (fun _ => (π.sym "time")) (π.pc code 189)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 188) (ForAllInputs (DataPushPre (π.pc code 188))) (callEffect (fun _ => (π.sym "time")) (π.pc code 189)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 189⟩) #v[]
    (.terminate (.call ⟨.fn "time", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 50, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 185) (movR64M64Effect (π.pc code 185) 7 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 185) (ForAllInputs (DataLoadPre (π.pc code 185) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 185) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 185) 7 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 178) (movR64M64Effect (π.pc code 178) 1 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 178) (ForAllInputs (DataLoadPre (π.pc code 178) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 178) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 178) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 179) (movR64R64Effect (π.pc code 179) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (movR64R64Effect (π.pc code 179) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 180) (leaR64Effect (π.pc code 180) 2 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (leaR64Effect (π.pc code 180) 2 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 181) (movR32R32Effect (π.pc code 181) 3 8 12) (EffectPart.reads (.reg (.gpr 8)) [.gpr 12] []) (.reg (.gpr 8))) #v[12]
    (.letOp (n := 62) (.exec (π.pc code 181) (fun s => s.RIP = (π.pc code 181)) (movR32R32Effect (π.pc code 181) 3 8 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 63) (.out (π.pc code 182) (movR64R64Effect (π.pc code 182) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 64) (.exec (π.pc code 182) (fun s => s.RIP = (π.pc code 182)) (movR64R64Effect (π.pc code 182) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 65) (.exec (π.pc code 183) (ForAllInputs (DataStorePre (π.pc code 183) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 183) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 183) 13 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 13, .gpr 4] [])) #v[13, 4]
    (.letOp (n := 66) (.out (π.pc code 184) (callEffect (fun _ => (π.sym "generate")) (π.pc code 185)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 184) (ForAllInputs (DataPushPre (π.pc code 184))) (callEffect (fun _ => (π.sym "generate")) (π.pc code 185)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.const ⟨64, π.pc code 185⟩) #v[]
    (.terminate (.call ⟨.fn "generate", RegMap.args [(0, 0), (1, 55), (2, 59), (3, 3), (4, 66), (5, 5), (6, 63), (7, 57), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ { target := .local 48, kept := #v[], arity := rfl, guard := some (Fin.last 68) })))))))))))))))

@[cfg_block] noncomputable def b46 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 18, RegMap.args (entryMap (live 46)) 55⟩)

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 175) (cmpR32R32Effect (π.pc code 175) 3 12 0) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 0] []) (.flag .ZF)) #v[12, 0]
    (.letOp (n := 56) (.out (π.pc code 175) (cmpR32R32Effect (π.pc code 175) 3 12 0) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 0] []) (.flag .SF)) #v[12, 0]
    (.letOp (n := 57) (.out (π.pc code 175) (cmpR32R32Effect (π.pc code 175) 3 12 0) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 0] []) (.flag .OF)) #v[12, 0]
    (.letOp (n := 58) (.exec (π.pc code 175) (fun s => s.RIP = (π.pc code 175)) (cmpR32R32Effect (π.pc code 175) 3 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 0]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 19, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 46, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 167) (xorR32R32Effect (π.pc code 167) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (xorR32R32Effect (π.pc code 167) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 168) (xorR32R32Effect (π.pc code 168) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (xorR32R32Effect (π.pc code 168) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 169) (movR32M32LowEffect (π.pc code 169) 0 (.sib 4 none 0 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 169) (ForAllInputs (DataLoadPre (π.pc code 169) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s ((π.pc code 169) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 169) 0 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 170) (ForAllInputs (DataStorePre (π.pc code 170) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 170) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 170) 2 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 62) (.out (π.pc code 171) (movR64M64Effect (π.pc code 171) 14 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 63) (.exec (π.pc code 171) (ForAllInputs (DataLoadPre (π.pc code 171) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 171) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 171) 14 (.rip (π.rel32 code 17))) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.exec (π.pc code 172) (ForAllInputs (DataStorePre (π.pc code 172) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 172) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 172) (.sib 4 none 0 (.d8 0x8)) 0x4130ed) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 173) (ForAllInputs (DataStorePre (π.pc code 173) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 173) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 173) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 66) (.exec (π.pc code 174) (ForAllInputs (DataStorePre (π.pc code 174) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 174) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 174) (.sib 4 none 0 (.d8 0x10)) 0x4130f6) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 45, RegMap.args [(0, 59), (1, 57), (2, 55), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 62), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 163) (movR64M64Effect (π.pc code 163) 6 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 163) (ForAllInputs (DataLoadPre (π.pc code 163) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 163) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 163) 6 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 164) (movR64R64Effect (π.pc code 164) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (movR64R64Effect (π.pc code 164) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 165) (movR32R32Effect (π.pc code 165) 3 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (movR32R32Effect (π.pc code 165) 3 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 166) (callEffect (fun _ => (π.sym "build_transformer")) (π.pc code 167)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 166) (ForAllInputs (DataPushPre (π.pc code 166))) (callEffect (fun _ => (π.sym "build_transformer")) (π.pc code 167)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 167⟩) #v[]
    (.terminate (.call ⟨.fn "build_transformer", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 44, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 159) (xorR32R32Effect (π.pc code 159) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (xorR32R32Effect (π.pc code 159) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 160) (leaR64Effect (π.pc code 160) 3 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (leaR64Effect (π.pc code 160) 3 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 161) (movR32Imm32Effect (π.pc code 161) 6 12 0x100) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (movR32Imm32Effect (π.pc code 161) 6 12 0x100) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 162) (callEffect (fun _ => (π.sym "time")) (π.pc code 163)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 162) (ForAllInputs (DataPushPre (π.pc code 162))) (callEffect (fun _ => (π.sym "time")) (π.pc code 163)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 163⟩) #v[]
    (.terminate (.call ⟨.fn "time", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 43, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 156) (movR64M64Effect (π.pc code 156) 0 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 156) (ForAllInputs (DataLoadPre (π.pc code 156) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 156) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 156) 0 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 157) (ForAllInputs (DataStorePre (π.pc code 157) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 157) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 157) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 153) (movR64M64Effect (π.pc code 153) 0 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 153) (ForAllInputs (DataLoadPre (π.pc code 153) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 153) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 153) 0 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 154) (ForAllInputs (DataStorePre (π.pc code 154) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 154) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 154) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 151) (movR32R32Effect (π.pc code 151) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (movR32R32Effect (π.pc code 151) 3 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 149) (movR64M64Effect (π.pc code 149) 7 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 149) (ForAllInputs (DataLoadPre (π.pc code 149) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 149) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 149) 7 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 150) (callEffect (fun _ => (π.sym "atoi")) (π.pc code 151)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 150) (ForAllInputs (DataPushPre (π.pc code 150))) (callEffect (fun _ => (π.sym "atoi")) (π.pc code 151)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 151⟩) #v[]
    (.terminate (.call ⟨.fn "atoi", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 39, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 145) (pxorXmmXmmEffect (π.pc code 145) 4 4 4) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 4] []) (.reg (.xmm 4))) #v[27, 27]
    (.letOp (n := 56) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (pxorXmmXmmEffect (π.pc code 145) 4 4 4) (Reg.operands [.xmm 4, .xmm 4] [])) #v[27, 27]
    (.letOp (n := 57) (.out (π.pc code 146) (cvtsd2ssXmmXmmEffect (π.pc code 146) 4 4 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 146) (cvtsd2ssXmmXmmEffect (π.pc code 146) 4 4 0) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 0, .mxcsr] []) (.reg (.xmm 4))) #v[55, 23, 39]
    (.letOp (n := 59) (.exec (π.pc code 146) (FpMasked (fun s => s.RIP = (π.pc code 146))) (cvtsd2ssXmmXmmEffect (π.pc code 146) 4 4 0) (Reg.operands [.xmm 4, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 60) (.exec (π.pc code 147) (ForAllInputs (DataStorePre (π.pc code 147) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 147) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 147) 5 4 (.sib 4 none 0 .none)) (Reg.operands [.xmm 4, .gpr 4] [])) #v[58, 4]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 58), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 143) (movR64M64Effect (π.pc code 143) 7 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 143) (ForAllInputs (DataLoadPre (π.pc code 143) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 143) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 143) 7 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 144) (callEffect (fun _ => (π.sym "atof")) (π.pc code 145)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 144) (ForAllInputs (DataPushPre (π.pc code 144))) (callEffect (fun _ => (π.sym "atof")) (π.pc code 145)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 145⟩) #v[]
    (.terminate (.call ⟨.fn "atof", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 37, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 141) (movsxdR64R32Effect (π.pc code 141) 3 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (movsxdR64R32Effect (π.pc code 141) 3 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 139) (movR64M64Effect (π.pc code 139) 7 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 139) (ForAllInputs (DataLoadPre (π.pc code 139) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 139) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 139) 7 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 140) (callEffect (fun _ => (π.sym "atoi")) (π.pc code 141)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 140) (ForAllInputs (DataPushPre (π.pc code 140))) (callEffect (fun _ => (π.sym "atoi")) (π.pc code 141)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 141⟩) #v[]
    (.terminate (.call ⟨.fn "atoi", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 35, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 135) (pxorXmmXmmEffect (π.pc code 135) 4 3 3) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 3] []) (.reg (.xmm 3))) #v[26, 26]
    (.letOp (n := 56) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (pxorXmmXmmEffect (π.pc code 135) 4 3 3) (Reg.operands [.xmm 3, .xmm 3] [])) #v[26, 26]
    (.letOp (n := 57) (.out (π.pc code 136) (cvtsd2ssXmmXmmEffect (π.pc code 136) 4 3 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 136) (cvtsd2ssXmmXmmEffect (π.pc code 136) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 0, .mxcsr] []) (.reg (.xmm 3))) #v[55, 23, 39]
    (.letOp (n := 59) (.exec (π.pc code 136) (FpMasked (fun s => s.RIP = (π.pc code 136))) (cvtsd2ssXmmXmmEffect (π.pc code 136) 4 3 0) (Reg.operands [.xmm 3, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 60) (.exec (π.pc code 137) (ForAllInputs (DataStorePre (π.pc code 137) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 137) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 137) 6 3 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.xmm 3, .gpr 4] [])) #v[58, 4]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 58), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 133) (movR64M64Effect (π.pc code 133) 7 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 133) (ForAllInputs (DataLoadPre (π.pc code 133) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 133) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 133) 7 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 134) (callEffect (fun _ => (π.sym "atof")) (π.pc code 135)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 134) (ForAllInputs (DataPushPre (π.pc code 134))) (callEffect (fun _ => (π.sym "atof")) (π.pc code 135)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 135⟩) #v[]
    (.terminate (.call ⟨.fn "atof", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 33, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 130) (movR64M64Effect (π.pc code 130) 0 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 130) (ForAllInputs (DataLoadPre (π.pc code 130) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 130) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 130) 0 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 131) (ForAllInputs (DataStorePre (π.pc code 131) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 131) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 131) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 121) (addR64Imm32Effect (π.pc code 121) 4 0x398) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (addR64Imm32Effect (π.pc code 121) 4 0x398) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 122) (xorR32R32Effect (π.pc code 122) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (xorR32R32Effect (π.pc code 122) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 123) (popR64Effect (π.pc code 123) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 123) (popR64Effect (π.pc code 123) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 123) (ForAllInputs (DataPopPre (π.pc code 123))) (popR64Effect (π.pc code 123) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 124) (popR64Effect (π.pc code 124) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 124) (popR64Effect (π.pc code 124) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 124) (ForAllInputs (DataPopPre (π.pc code 124))) (popR64Effect (π.pc code 124) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 125) (popR64Effect (π.pc code 125) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 125) (popR64Effect (π.pc code 125) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 125) (ForAllInputs (DataPopPre (π.pc code 125))) (popR64Effect (π.pc code 125) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 126) (popR64Effect (π.pc code 126) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 126) (popR64Effect (π.pc code 126) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 126) (ForAllInputs (DataPopPre (π.pc code 126))) (popR64Effect (π.pc code 126) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 127) (popR64Effect (π.pc code 127) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 127) (popR64Effect (π.pc code 127) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 127) (ForAllInputs (DataPopPre (π.pc code 127))) (popR64Effect (π.pc code 127) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 128) (popR64Effect (π.pc code 128) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 128) (popR64Effect (π.pc code 128) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 128) (ForAllInputs (DataPopPre (π.pc code 128))) (popR64Effect (π.pc code 128) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.letOp (n := 77) (.out (π.pc code 129) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[75]
    (.letOp (n := 78) (.out (π.pc code 129) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 129) (ForAllInputs (DataRetPre (π.pc code 129))) (retEffect) (Reg.operands [.gpr 4] [])) #v[75]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 78), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80) (some ⟨77, by decide⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 119) (movR64R64Effect (π.pc code 119) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (movR64R64Effect (π.pc code 119) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 120) (callEffect (fun _ => (π.sym "free_transformer")) (π.pc code 121)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 120) (ForAllInputs (DataPushPre (π.pc code 120))) (callEffect (fun _ => (π.sym "free_transformer")) (π.pc code 121)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 121⟩) #v[]
    (.terminate (.call ⟨.fn "free_transformer", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 30, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 117) (movR64R64Effect (π.pc code 117) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (movR64R64Effect (π.pc code 117) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 118) (callEffect (fun _ => (π.sym "free_tokenizer")) (π.pc code 119)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 118) (ForAllInputs (DataPushPre (π.pc code 118))) (callEffect (fun _ => (π.sym "free_tokenizer")) (π.pc code 119)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 119⟩) #v[]
    (.terminate (.call ⟨.fn "free_tokenizer", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 29, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (callEffect (fun _ => (π.sym "free")) (π.pc code 117)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 116) (ForAllInputs (DataPushPre (π.pc code 116))) (callEffect (fun _ => (π.sym "free")) (π.pc code 117)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 117⟩) #v[]
    (.terminate (.call ⟨.fn "free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 28, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 115) (movR64M64Effect (π.pc code 115) 7 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 115) (ForAllInputs (DataLoadPre (π.pc code 115) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 115) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 115) 7 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 107) (movR64M64Effect (π.pc code 107) 8 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 107) (ForAllInputs (DataLoadPre (π.pc code 107) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 107) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 107) 8 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 108) (movR64M64Effect (π.pc code 108) 1 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 108) (ForAllInputs (DataLoadPre (π.pc code 108) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 108) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 108) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 109) (movR64R64Effect (π.pc code 109) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (movR64R64Effect (π.pc code 109) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 110) (movR32R32Effect (π.pc code 110) 3 9 12) (EffectPart.reads (.reg (.gpr 9)) [.gpr 12] []) (.reg (.gpr 9))) #v[12]
    (.letOp (n := 62) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (movR32R32Effect (π.pc code 110) 3 9 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 63) (.out (π.pc code 111) (leaR64Effect (π.pc code 111) 2 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (leaR64Effect (π.pc code 111) 2 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.out (π.pc code 112) (movR64R64Effect (π.pc code 112) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 66) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (movR64R64Effect (π.pc code 112) 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 67) (.exec (π.pc code 113) (ForAllInputs (DataStorePre (π.pc code 113) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 113) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 113) 13 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 13, .gpr 4] [])) #v[13, 4]
    (.letOp (n := 68) (.out (π.pc code 114) (callEffect (fun _ => (π.sym "chat")) (π.pc code 115)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 114) (ForAllInputs (DataPushPre (π.pc code 114))) (callEffect (fun _ => (π.sym "chat")) (π.pc code 115)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.const ⟨64, π.pc code 115⟩) #v[]
    (.terminate (.call ⟨.fn "chat", RegMap.args [(0, 0), (1, 57), (2, 63), (3, 3), (4, 68), (5, 5), (6, 65), (7, 59), (8, 55), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 26, kept := #v[], arity := rfl, guard := some (Fin.last 70) })))))))))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 105) (testR32R32Effect (π.pc code 105) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (testR32R32Effect (π.pc code 105) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 51, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 25, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR64M64Effect (π.pc code 102) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 102) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 102) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 103) (movR32Imm32Effect (π.pc code 103) 5 6 0x413104) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movR32Imm32Effect (π.pc code 103) 5 6 0x413104) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 104) (callEffect (fun _ => (π.sym "strcmp")) (π.pc code 105)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 104) (ForAllInputs (DataPushPre (π.pc code 104))) (callEffect (fun _ => (π.sym "strcmp")) (π.pc code 105)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 105⟩) #v[]
    (.terminate (.call ⟨.fn "strcmp", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 24, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (testR32R32Effect (π.pc code 100) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (testR32R32Effect (π.pc code 100) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 47, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (movR64M64Effect (π.pc code 96) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 96) (ForAllInputs (DataLoadPre (π.pc code 96) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 96) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 96) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 97) (movR32Imm32Effect (π.pc code 97) 5 6 0x4130ed) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (movR32Imm32Effect (π.pc code 97) 5 6 0x4130ed) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 98) (movR64R64Effect (π.pc code 98) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (movR64R64Effect (π.pc code 98) 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 99) (callEffect (fun _ => (π.sym "strcmp")) (π.pc code 100)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 99) (ForAllInputs (DataPushPre (π.pc code 99))) (callEffect (fun _ => (π.sym "strcmp")) (π.pc code 100)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 100⟩) #v[]
    (.terminate (.call ⟨.fn "strcmp", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 22, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 90) (movsxdR64M32Effect (π.pc code 90) 5 0 (.sib 4 none 0 (.d8 0x64))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 90) (ForAllInputs (DataLoadPre (π.pc code 90) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x64)) s ((π.pc code 90) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 90) 5 0 (.sib 4 none 0 (.d8 0x64))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 91) (ForAllInputs (DataStorePre (π.pc code 91) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x48)) s ((π.pc code 91) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 91) 13 (.sib 4 none 0 (.d8 0x48))) (Reg.operands [.gpr 13, .gpr 4] [])) #v[13, 4]
    (.letOp (n := 58) (.exec (π.pc code 92) (ForAllInputs (DataStorePre (π.pc code 92) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 92) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 92) 14 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 14, .gpr 4] [])) #v[14, 4]
    (.letOp (n := 59) (.out (π.pc code 93) (leaR64Effect (π.pc code 93) 7 (.abs (some 0) 3 0x0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (leaR64Effect (π.pc code 93) 7 (.abs (some 0) 3 0x0)) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 94) (ForAllInputs (DataStorePre (π.pc code 94) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 94) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 94) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 62) (.out (π.pc code 95) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 96)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 95) (ForAllInputs (DataPushPre (π.pc code 95))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 96)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 96⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 21, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 85) (movR64M64Effect (π.pc code 85) 6 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 85) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 85) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 86) (movR32M32LowEffect (π.pc code 86) 2 (.sib 4 none 0 (.d8 0x64))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 86) (ForAllInputs (DataLoadPre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x64)) s ((π.pc code 86) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 86) 2 (.sib 4 none 0 (.d8 0x64))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 87) (leaR64Effect (π.pc code 87) 5 (.sib 4 none 0 (.d32 0x170))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (leaR64Effect (π.pc code 87) 5 (.sib 4 none 0 (.d32 0x170))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 88) (movR64R64Effect (π.pc code 88) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (movR64R64Effect (π.pc code 88) 7 5) (Reg.operands [.gpr 5] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 89) (callEffect (fun _ => (π.sym "build_tokenizer")) (π.pc code 90)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 89) (ForAllInputs (DataPushPre (π.pc code 89))) (callEffect (fun _ => (π.sym "build_tokenizer")) (π.pc code 90)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 90⟩) #v[]
    (.terminate (.call ⟨.fn "build_tokenizer", RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 63), (5, 59), (6, 55), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 20, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (movR32R32Effect (π.pc code 84) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR32R32Effect (π.pc code 84) 3 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (movR32M32LowEffect (π.pc code 81) 0 (.sib 4 none 0 (.d8 0x68))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 81) (ForAllInputs (DataLoadPre (π.pc code 81) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x68)) s ((π.pc code 81) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 81) 0 (.sib 4 none 0 (.d8 0x68))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 82) (testR32R32Effect (π.pc code 82) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 58) (.out (π.pc code 82) (testR32R32Effect (π.pc code 82) 3 12 12) (EffectPart.reads (.flag .SF) [.gpr 12, .gpr 12] []) (.flag .SF)) #v[12, 12]
    (.letOp (n := 59) (.out (π.pc code 82) (testR32R32Effect (π.pc code 82) 3 12 12) (EffectPart.reads (.flag .OF) [.gpr 12, .gpr 12] []) (.flag .OF)) #v[12, 12]
    (.letOp (n := 60) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (testR32R32Effect (π.pc code 82) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 45, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 18, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 73) (movssXmmM32Effect (π.pc code 73) 5 2 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 2)) [.gpr 4] []) (.reg (.xmm 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 73) (ForAllInputs (DataLoadPre (π.pc code 73) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 73) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 73) 5 2 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 74) (movapsXmmXmmEffect (π.pc code 74) 3 6 0) (EffectPart.reads (.reg (.xmm 6)) [.xmm 0] []) (.reg (.xmm 6))) #v[23]
    (.letOp (n := 58) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movapsXmmXmmEffect (π.pc code 74) 3 6 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 59) (.out (π.pc code 75) (movR64M64Effect (π.pc code 75) 6 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 75) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 75) 6 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 76) (leaR64Effect (π.pc code 76) 3 (.sib 4 none 0 (.d8 0x50))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (leaR64Effect (π.pc code 76) 3 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 77) (movR64R64Effect (π.pc code 77) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movR64R64Effect (π.pc code 77) 7 3) (Reg.operands [.gpr 3] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 78) (unpcklpsXmmXmmEffect (π.pc code 78) 3 6 2) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 2] []) (.reg (.xmm 6))) #v[57, 55]
    (.letOp (n := 66) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (unpcklpsXmmXmmEffect (π.pc code 78) 3 6 2) (Reg.operands [.xmm 6, .xmm 2] [])) #v[57, 55]
    (.letOp (n := 67) (.out (π.pc code 79) (movqR64XmmEffect (π.pc code 79) 5 14 6) (EffectPart.reads (.reg (.gpr 14)) [.xmm 6] []) (.reg (.gpr 14))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movqR64XmmEffect (π.pc code 79) 5 14 6) (Reg.operands [.xmm 6] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 80) (callEffect (fun _ => (π.sym "build_transformer")) (π.pc code 81)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 80) (ForAllInputs (DataPushPre (π.pc code 80))) (callEffect (fun _ => (π.sym "build_transformer")) (π.pc code 81)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 81⟩) #v[]
    (.terminate (.call ⟨.fn "build_transformer", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 61), (4, 69), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 67), (15, 15), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 65), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 72) (ForAllInputs (DataStorePre (π.pc code 72) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 72) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 72) 7 (.sib 4 none 0 .none) 0x3f666666) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (comissXmmM32Effect (π.pc code 70) 7 7 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[30, 39]
    (.letOp (n := 56) (.out (π.pc code 70) (comissXmmM32Effect (π.pc code 70) 7 7 (.rip (π.rel32 code 1))) (EffectPart.reads (.flag .CF) [.xmm 7, .mxcsr] []) (.flag .CF)) #v[30, 39]
    (.letOp (n := 57) (.out (π.pc code 70) (comissXmmM32Effect (π.pc code 70) 7 7 (.rip (π.rel32 code 1))) (EffectPart.reads (.flag .ZF) [.xmm 7, .mxcsr] []) (.flag .ZF)) #v[30, 39]
    (.letOp (n := 58) (.exec (π.pc code 70) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 70) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 70) + BitVec.ofNat 64 7)) 4))) (comissXmmM32Effect (π.pc code 70) 7 7 (.rip (π.rel32 code 1))) (Reg.operands [.xmm 7, .mxcsr] [])) #v[30, 39]
    (.letOp (n := 59) (.pure (condOp 6)) #v[56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 56) (movssXmmM32Effect (π.pc code 56) 6 0 (.sib 4 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 56) (ForAllInputs (DataLoadPre (π.pc code 56) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 56) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 56) 6 0 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 57) (pxorXmmXmmEffect (π.pc code 57) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 58) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (pxorXmmXmmEffect (π.pc code 57) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 59) (.out (π.pc code 58) (movssXmmM32Effect (π.pc code 58) 5 7 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.xmm 7)) [.gpr 4] []) (.reg (.xmm 7))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 58) (ForAllInputs (DataLoadPre (π.pc code 58) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 58) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 58) 5 7 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 59) (movapsXmmXmmEffect (π.pc code 59) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (movapsXmmXmmEffect (π.pc code 59) 3 1 0) (Reg.operands [.xmm 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 60) (movapsXmmXmmEffect (π.pc code 60) 3 5 0) (EffectPart.reads (.reg (.xmm 5)) [.xmm 0] []) (.reg (.xmm 5))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (movapsXmmXmmEffect (π.pc code 60) 3 5 0) (Reg.operands [.xmm 0] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 61) (cmpssXmmXmmImm8Effect (π.pc code 61) 5 1 2 0x5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[61, 57, 39]
    (.letOp (n := 66) (.out (π.pc code 61) (cmpssXmmXmmImm8Effect (π.pc code 61) 5 1 2 0x5) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[61, 57, 39]
    (.letOp (n := 67) (.exec (π.pc code 61) (FpMasked (fun s => s.RIP = (π.pc code 61))) (cmpssXmmXmmImm8Effect (π.pc code 61) 5 1 2 0x5) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[61, 57, 39]
    (.letOp (n := 68) (.out (π.pc code 62) (pxorXmmXmmEffect (π.pc code 62) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[57, 57]
    (.letOp (n := 69) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (pxorXmmXmmEffect (π.pc code 62) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[57, 57]
    (.letOp (n := 70) (.out (π.pc code 63) (andpsXmmXmmEffect (π.pc code 63) 3 5 1) (EffectPart.reads (.reg (.xmm 5)) [.xmm 5, .xmm 1] []) (.reg (.xmm 5))) #v[63, 66]
    (.letOp (n := 71) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (andpsXmmXmmEffect (π.pc code 63) 3 5 1) (Reg.operands [.xmm 5, .xmm 1] [])) #v[63, 66]
    (.letOp (n := 72) (.out (π.pc code 64) (andnpsXmmXmmEffect (π.pc code 64) 3 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2] []) (.reg (.xmm 1))) #v[66, 68]
    (.letOp (n := 73) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (andnpsXmmXmmEffect (π.pc code 64) 3 1 2) (Reg.operands [.xmm 1, .xmm 2] [])) #v[66, 68]
    (.letOp (n := 74) (.out (π.pc code 65) (movapsXmmXmmEffect (π.pc code 65) 3 0 5) (EffectPart.reads (.reg (.xmm 0)) [.xmm 5] []) (.reg (.xmm 0))) #v[70]
    (.letOp (n := 75) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (movapsXmmXmmEffect (π.pc code 65) 3 0 5) (Reg.operands [.xmm 5] [])) #v[70]
    (.letOp (n := 76) (.out (π.pc code 66) (orpsXmmXmmEffect (π.pc code 66) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1] []) (.reg (.xmm 0))) #v[74, 72]
    (.letOp (n := 77) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (orpsXmmXmmEffect (π.pc code 66) 3 0 1) (Reg.operands [.xmm 0, .xmm 1] [])) #v[74, 72]
    (.letOp (n := 78) (.out (π.pc code 67) (pxorXmmXmmEffect (π.pc code 67) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[72, 72]
    (.letOp (n := 79) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (pxorXmmXmmEffect (π.pc code 67) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[72, 72]
    (.letOp (n := 80) (.out (π.pc code 68) (comissXmmXmmEffect (π.pc code 68) 3 1 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[78, 59, 65]
    (.letOp (n := 81) (.out (π.pc code 68) (comissXmmXmmEffect (π.pc code 68) 3 1 7) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 7, .mxcsr] []) (.flag .CF)) #v[78, 59, 65]
    (.letOp (n := 82) (.out (π.pc code 68) (comissXmmXmmEffect (π.pc code 68) 3 1 7) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 7, .mxcsr] []) (.flag .ZF)) #v[78, 59, 65]
    (.letOp (n := 83) (.exec (π.pc code 68) (FpMasked (fun s => s.RIP = (π.pc code 68))) (comissXmmXmmEffect (π.pc code 68) 3 1 7) (Reg.operands [.xmm 1, .xmm 7, .mxcsr] [])) #v[78, 59, 65]
    (.letOp (n := 84) (.pure (condOp 7)) #v[81, 82]
    (.terminate (.condBr (Fin.last 84) ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 81), (19, 82), (22, 22), (23, 76), (24, 78), (25, 68), (26, 26), (27, 27), (28, 70), (30, 59), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 81), (19, 82), (22, 22), (23, 76), (24, 78), (25, 68), (26, 26), (27, 27), (28, 70), (30, 59), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 54) (testR64R64Effect (π.pc code 54) 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 56) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (testR64R64Effect (π.pc code 54) 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 49, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (addR64Imm8Effect (π.pc code 51) 15 0x10) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (addR64Imm8Effect (π.pc code 51) 15 0x10) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 52) (cmpR64R64Effect (π.pc code 52) 15 5) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 5] []) (.flag .ZF)) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (cmpR64R64Effect (π.pc code 52) 15 5) (Reg.operands [.gpr 15, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR64M64Effect (π.pc code 47) 0 (.base 15 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.base 15 (.d8 0x18)) s ((π.pc code 47) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 47) 0 (.base 15 (.d8 0x18))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 48) (ForAllInputs (DataStorePre (π.pc code 48) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 48) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 48) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 58) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (fun _ => nopEffect (π.pc code 49) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (fun _ => nopEffect (π.pc code 50) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movzxR32R8Effect (π.pc code 45) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movzxR32R8Effect (π.pc code 45) 3 0 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 46) (jmpM64Effect (π.pc code 46) 7 (.abs (some 0) 3 0x413400)) (EffectPart.reads (.target) [.gpr 0] []) (.target)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 46) (ForAllInputs (DataJmpMemPre (π.pc code 46) 7 (.abs (some 0) 3 0x413400))) (jmpM64Effect (π.pc code 46) 7 (.abs (some 0) 3 0x413400)) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.switchBr ⟨57, by decide⟩ (VM.tableEdges π code [41, 52, 40, 38, 36, 34, 32, 31, 10] (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59)))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (movzxR32M8Effect (π.pc code 41) 5 0 (.base 14 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.base 14 (.d8 0x1)) s ((π.pc code 41) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 41) 5 0 (.base 14 (.d8 0x1))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 42) (subR32Imm8Effect (π.pc code 42) 3 0 0x69) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (subR32Imm8Effect (π.pc code 42) 3 0 0x69) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 43) (cmpAlImm8Effect (π.pc code 43) 0x11) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 43) (cmpAlImm8Effect (π.pc code 43) 0x11) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (cmpAlImm8Effect (π.pc code 43) 0x11) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 52, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 9, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (cmpR64Imm8Effect (π.pc code 39) 0 0x2) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (cmpR64Imm8Effect (π.pc code 39) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 52, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64R64Effect (π.pc code 37) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR64R64Effect (π.pc code 37) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 38) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 39)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 38) (ForAllInputs (DataPushPre (π.pc code 38))) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 39)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 39⟩) #v[]
    (.terminate (.call ⟨.fn "strlen", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movR64M64Effect (π.pc code 34) 14 (.base 15 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 15] []) (.reg (.gpr 14))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 34) (ForAllInputs (DataLoadPre (π.pc code 34) (fun s => AddrMode.addr (.base 15 (.d8 0x10)) s ((π.pc code 34) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 34) 14 (.base 15 (.d8 0x10))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 35) (cmpM8Imm8Effect (π.pc code 35) 4 (.base 14 .none) 0x2d) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 35) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 35) 4 (.base 14 .none) 0x2d) (Reg.operands [.gpr 14] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 52, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (cmpR64R64Effect (π.pc code 32) 15 3) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 3] []) (.flag .ZF)) #v[15, 3]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (cmpR64R64Effect (π.pc code 32) 15 3) (Reg.operands [.gpr 15, .gpr 3] [])) #v[15, 3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 52, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (shrR32Effect (π.pc code 23) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (shrR32Effect (π.pc code 23) 2 0 1) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 24) (shlR64Effect (π.pc code 24) 4 3 4) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (shlR64Effect (π.pc code 24) 4 3 4) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[3]
    (.letOp (n := 59) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 25) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 25) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 26) (ForAllInputs (DataStorePre (π.pc code 26) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 26) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 26) 8 (.sib 4 none 0 (.d8 0x4)) 0x3f800000) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 27) (shlR64Effect (π.pc code 27) 4 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (shlR64Effect (π.pc code 27) 4 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 28) (addR64R64Effect (π.pc code 28) 3 6) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 6] []) (.reg (.gpr 3))) #v[57, 6]
    (.letOp (n := 64) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (addR64R64Effect (π.pc code 28) 3 6) (Reg.operands [.gpr 3, .gpr 6] [])) #v[57, 6]
    (.letOp (n := 65) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 29) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 29) (.sib 4 none 0 (.d8 0x10)) 0x4130f6) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.out (π.pc code 30) (leaR64Effect (π.pc code 30) 5 (.sib 6 (some 0) 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 6, .gpr 0] []) (.reg (.gpr 5))) #v[6, 61]
    (.letOp (n := 67) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (leaR64Effect (π.pc code 30) 5 (.sib 6 (some 0) 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 61]
    (.letOp (n := 68) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (fun _ => nopEffect (π.pc code 31) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 63), (4, 4), (5, 66), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movR32R32Effect (π.pc code 13) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR32R32Effect (π.pc code 13) 2 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 14) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 14) 7 (.sib 4 none 0 .none) 0x3f666666) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 15 6) (EffectPart.reads (.reg (.gpr 15)) [.gpr 6] []) (.reg (.gpr 15))) #v[6]
    (.letOp (n := 59) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 15 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 60) (.out (π.pc code 16) (xorR32R32Effect (π.pc code 16) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (xorR32R32Effect (π.pc code 16) 3 13 13) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 17) (shrR32Effect (π.pc code 17) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (shrR32Effect (π.pc code 17) 2 0 1) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 64) (.out (π.pc code 18) (movR32Imm32Effect (π.pc code 18) 6 12 0x100) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR32Imm32Effect (π.pc code 18) 6 12 0x100) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 19) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 19) (.sib 4 none 0 (.d8 0x20)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.out (π.pc code 20) (leaR32Effect (π.pc code 20) 3 3 (.base 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[62]
    (.letOp (n := 68) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR32Effect (π.pc code 20) 3 3 (.base 0 (.d8 0xff))) (Reg.operands [.gpr 0] [])) #v[62]
    (.letOp (n := 69) (.out (π.pc code 21) (leaR32Effect (π.pc code 21) 3 0 (.base 7 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (leaR32Effect (π.pc code 21) 3 0 (.base 7 (.d8 0xfd))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 71) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 22) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 22) (.sib 4 none 0 (.d8 0x8)) 0x4130ed) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 69), (1, 1), (2, 2), (3, 67), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 64), (13, 60), (14, 14), (15, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR64M64Effect (π.pc code 9) 0 (.base 6 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 6 (.d8 0x8)) s ((π.pc code 9) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 9) 0 (.base 6 (.d8 0x8))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 10) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 10) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 58) (.out (π.pc code 11) (cmpR32Imm8Effect (π.pc code 11) 3 7 0x2) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR32Imm8Effect (π.pc code 11) 3 7 0x2) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 42, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 2, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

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
    (.letOp (n := 67) (.out (π.pc code 6) (subR64Imm32Effect (π.pc code 6) 4 0x398) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm32Effect (π.pc code 6) 4 0x398) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 7) (cmpR32Imm8Effect (π.pc code 7) 3 7 0x1) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 70) (.out (π.pc code 7) (cmpR32Imm8Effect (π.pc code 7) 3 7 0x1) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[7]
    (.letOp (n := 71) (.out (π.pc code 7) (cmpR32Imm8Effect (π.pc code 7) 3 7 0x1) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[7]
    (.letOp (n := 72) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (cmpR32Imm8Effect (π.pc code 7) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 73) (.pure (condOp 14)) #v[69, 70, 71]
    (.terminate (.condBr (Fin.last 73) ⟨.local 52, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (20, 70), (21, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (20, 70), (21, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩))))))))))))))))))))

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

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"main", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x401090 : Nat := 0
noncomputable abbrev block_0x4010aa : Nat := 1
noncomputable abbrev block_0x4010bc : Nat := 2
noncomputable abbrev block_0x4010eb : Nat := 3
noncomputable abbrev block_0x401120 : Nat := 4
noncomputable abbrev block_0x401129 : Nat := 5
noncomputable abbrev block_0x401137 : Nat := 6
noncomputable abbrev block_0x40113f : Nat := 7
noncomputable abbrev block_0x401149 : Nat := 8
noncomputable abbrev block_0x401159 : Nat := 9
noncomputable abbrev block_0x401168 : Nat := 10
noncomputable abbrev block_0x401180 : Nat := 11
noncomputable abbrev block_0x401189 : Nat := 12
noncomputable abbrev block_0x401192 : Nat := 13
noncomputable abbrev block_0x4011c5 : Nat := 14
noncomputable abbrev block_0x4011ce : Nat := 15
noncomputable abbrev block_0x4011d5 : Nat := 16
noncomputable abbrev block_0x4011f7 : Nat := 17
noncomputable abbrev block_0x401204 : Nat := 18
noncomputable abbrev block_0x401207 : Nat := 19
noncomputable abbrev block_0x401220 : Nat := 20
noncomputable abbrev block_0x401240 : Nat := 21
noncomputable abbrev block_0x401252 : Nat := 22
noncomputable abbrev block_0x40125a : Nat := 23
noncomputable abbrev block_0x401269 : Nat := 24
noncomputable abbrev block_0x401271 : Nat := 25
noncomputable abbrev block_0x401293 : Nat := 26
noncomputable abbrev block_0x401298 : Nat := 27
noncomputable abbrev block_0x40129d : Nat := 28
noncomputable abbrev block_0x4012a5 : Nat := 29
noncomputable abbrev block_0x4012ad : Nat := 30
noncomputable abbrev block_0x4012c8 : Nat := 31
noncomputable abbrev block_0x4012e0 : Nat := 32
noncomputable abbrev block_0x4012e9 : Nat := 33
noncomputable abbrev block_0x401300 : Nat := 34
noncomputable abbrev block_0x401309 : Nat := 35
noncomputable abbrev block_0x401318 : Nat := 36
noncomputable abbrev block_0x401321 : Nat := 37
noncomputable abbrev block_0x401338 : Nat := 38
noncomputable abbrev block_0x401341 : Nat := 39
noncomputable abbrev block_0x401350 : Nat := 40
noncomputable abbrev block_0x401360 : Nat := 41
noncomputable abbrev block_0x40136e : Nat := 42
noncomputable abbrev block_0x401380 : Nat := 43
noncomputable abbrev block_0x401390 : Nat := 44
noncomputable abbrev block_0x4013bb : Nat := 45
noncomputable abbrev block_0x4013c4 : Nat := 46
noncomputable abbrev block_0x4013c9 : Nat := 47
noncomputable abbrev block_0x4013e6 : Nat := 48
noncomputable abbrev block_0x4013f0 : Nat := 49
noncomputable abbrev block_0x4013f7 : Nat := 50
noncomputable abbrev block_0x4013ff : Nat := 51
noncomputable abbrev block_0x401417 : Nat := 52
noncomputable abbrev block_0x40141e : Nat := 53

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 54 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 54 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.main
