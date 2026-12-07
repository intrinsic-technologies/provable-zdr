/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cvtss2sd
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xorps
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.sincosf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x56, 0x66, 0x0F, 0x7E, 0xC2, 0x41, 0x54, 0x89, 0xD0, 0x55, 0x25, 0xFF, 0xFF, 0xFF, 0x7F,
    0x48, 0x89, 0xFD, 0x53, 0x48, 0x89, 0xF3, 0x48, 0x83, 0xEC, 0x28, 0x3D, 0xDA, 0x0F, 0x49, 0x3F,
    0x77, 0x71, 0x3D, 0xFF, 0xFF, 0x7F, 0x39, 0x77, 0x39, 0x81, 0xE2, 0x00, 0x00, 0xF0, 0x7F, 0x0F,
    0x28, 0xC8, 0x75, 0x24, 0xF3, 0x0F, 0x59, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x11, 0x45,
    0x00, 0xC7, 0x03, 0x00, 0x00, 0x80, 0x3F, 0xF3, 0x0F, 0x11, 0x4C, 0x24, 0x18, 0x48, 0x83, 0xC4,
    0x28, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5E, 0xC3, 0xF3, 0x0F, 0x58, 0x0D, 0x00, 0x00, 0x00, 0x00,
    0xEB, 0xDA, 0x66, 0x0F, 0xEF, 0xC9, 0xF3, 0x0F, 0x5A, 0xC8, 0x66, 0x0F, 0x28, 0xC1, 0xF2, 0x0F,
    0x11, 0x4C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x10, 0x4C, 0x24, 0x08, 0xF3,
    0x0F, 0x11, 0x45, 0x00, 0x66, 0x0F, 0x28, 0xC1, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x11,
    0x03, 0xEB, 0xBA, 0xC1, 0xEA, 0x1F, 0x3D, 0xD1, 0x53, 0x7B, 0x40, 0x0F, 0x87, 0xC7, 0x00, 0x00,
    0x00, 0xF3, 0x0F, 0x5A, 0xC0, 0x3D, 0xE3, 0xCB, 0x16, 0x40, 0x77, 0x60, 0x85, 0xD2, 0x74, 0x3F,
    0xF2, 0x0F, 0x10, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x58, 0xC8, 0x66, 0x0F, 0x28, 0xC1,
    0xF2, 0x0F, 0x11, 0x4C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x57, 0x05, 0x00, 0x00,
    0x00, 0x00, 0xF2, 0x0F, 0x10, 0x4C, 0x24, 0x08, 0xF3, 0x0F, 0x11, 0x45, 0x00, 0x66, 0x0F, 0x28,
    0xC1, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x11, 0x03, 0xE9, 0x5E, 0xFF, 0xFF, 0xFF, 0xF2,
    0x0F, 0x10, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x5C, 0xC8, 0x66, 0x0F, 0x28, 0xC1, 0xF2,
    0x0F, 0x11, 0x4C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xC6, 0x66, 0x0F, 0x28, 0xC8,
    0x85, 0xD2, 0x74, 0x4A, 0xF2, 0x0F, 0x58, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x28, 0xC1,
    0xF2, 0x0F, 0x11, 0x4C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x10, 0x15, 0x00,
    0x00, 0x00, 0x00, 0xF2, 0x0F, 0x10, 0x4C, 0x24, 0x08, 0x0F, 0x57, 0xC2, 0xF3, 0x0F, 0x11, 0x45,
    0x00, 0x66, 0x0F, 0x28, 0xC1, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x10, 0x15, 0x00, 0x00,
    0x00, 0x00, 0x0F, 0x57, 0xC2, 0xF3, 0x0F, 0x11, 0x03, 0xE9, 0xEF, 0xFE, 0xFF, 0xFF, 0xF2, 0x0F,
    0x5C, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xB4, 0x3D, 0xD5, 0x31, 0xE2, 0x40, 0x0F, 0x87, 0x8F,
    0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC9, 0xF3, 0x0F, 0x5A, 0xC8, 0x3D, 0xDF, 0xED, 0xAF, 0x40,
    0x77, 0x62, 0x85, 0xD2, 0x74, 0x3B, 0xF2, 0x0F, 0x58, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F,
    0x28, 0xC1, 0xF2, 0x0F, 0x11, 0x4C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x10,
    0x4C, 0x24, 0x08, 0xF3, 0x0F, 0x11, 0x45, 0x00, 0x66, 0x0F, 0x28, 0xC1, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x0F, 0x57, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x11, 0x03, 0xE9, 0x8C, 0xFE, 0xFF,
    0xFF, 0xF2, 0x0F, 0x5C, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x28, 0xC1, 0xF2, 0x0F, 0x11,
    0x4C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x57, 0x05, 0x00, 0x00, 0x00, 0x00, 0xE9,
    0xEE, 0xFE, 0xFF, 0xFF, 0x85, 0xD2, 0x74, 0x0D, 0xF2, 0x0F, 0x58, 0x0D, 0x00, 0x00, 0x00, 0x00,
    0xE9, 0x75, 0xFE, 0xFF, 0xFF, 0xF2, 0x0F, 0x5C, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x68, 0xFE,
    0xFF, 0xFF, 0x3D, 0xFF, 0xFF, 0x7F, 0x7F, 0x76, 0x11, 0xF3, 0x0F, 0x5C, 0xC0, 0xF3, 0x0F, 0x11,
    0x06, 0xF3, 0x0F, 0x11, 0x07, 0xE9, 0x33, 0xFE, 0xFF, 0xFF, 0x48, 0x8D, 0x7C, 0x24, 0x18, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x10, 0x44, 0x24, 0x18, 0x41, 0x89, 0xC4, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x66, 0x41, 0x0F, 0x7E, 0xC6, 0xF2, 0x0F, 0x10, 0x44, 0x24, 0x18, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x44, 0x89, 0xE0, 0x83, 0xE0, 0x03, 0x83, 0xF8, 0x01, 0x74, 0x16, 0x83, 0xF8, 0x02,
    0x74, 0x2B, 0x85, 0xC0, 0x75, 0x48, 0x44, 0x89, 0x75, 0x00, 0xF3, 0x0F, 0x11, 0x03, 0xE9, 0xEA,
    0xFD, 0xFF, 0xFF, 0xF3, 0x0F, 0x11, 0x45, 0x00, 0x66, 0x41, 0x0F, 0x6E, 0xC6, 0x0F, 0x57, 0x05,
    0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x11, 0x03, 0xE9, 0xD0, 0xFD, 0xFF, 0xFF, 0xF3, 0x0F, 0x10,
    0x0D, 0x00, 0x00, 0x00, 0x00, 0x66, 0x41, 0x0F, 0x6E, 0xD6, 0x0F, 0x57, 0xD1, 0x0F, 0x57, 0xC1,
    0xF3, 0x0F, 0x11, 0x55, 0x00, 0xF3, 0x0F, 0x11, 0x03, 0xE9, 0xAF, 0xFD, 0xFF, 0xFF, 0x0F, 0x57,
    0x05, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x11, 0x45, 0x00, 0x44, 0x89, 0x33, 0xE9, 0x9B, 0xFD,
    0xFF, 0xFF]
  instrs := [(0x0, 2), (0x2, 4), (0x6, 2), (0x8, 2), (0xa, 1), (0xb, 5), (0x10, 3), (0x13, 1),
    (0x14, 3), (0x17, 4), (0x1b, 5), (0x20, 2), (0x22, 5), (0x27, 2), (0x29, 6), (0x2f, 3),
    (0x32, 2), (0x34, 8), (0x3c, 5), (0x41, 6), (0x47, 6), (0x4d, 4), (0x51, 1), (0x52, 1),
    (0x53, 2), (0x55, 2), (0x57, 1), (0x58, 8), (0x60, 2), (0x62, 4), (0x66, 4), (0x6a, 4),
    (0x6e, 6), (0x74, 5), (0x79, 6), (0x7f, 5), (0x84, 4), (0x88, 5), (0x8d, 4), (0x91, 2),
    (0x93, 3), (0x96, 5), (0x9b, 6), (0xa1, 4), (0xa5, 5), (0xaa, 2), (0xac, 2), (0xae, 2),
    (0xb0, 8), (0xb8, 4), (0xbc, 4), (0xc0, 6), (0xc6, 5), (0xcb, 7), (0xd2, 6), (0xd8, 5),
    (0xdd, 4), (0xe1, 5), (0xe6, 4), (0xea, 5), (0xef, 8), (0xf7, 4), (0xfb, 4), (0xff, 6),
    (0x105, 5), (0x10a, 2), (0x10c, 4), (0x110, 2), (0x112, 2), (0x114, 8), (0x11c, 4), (0x120, 6),
    (0x126, 5), (0x12b, 8), (0x133, 6), (0x139, 3), (0x13c, 5), (0x141, 4), (0x145, 5), (0x14a, 8),
    (0x152, 3), (0x155, 4), (0x159, 5), (0x15e, 8), (0x166, 2), (0x168, 5), (0x16d, 6), (0x173, 4),
    (0x177, 4), (0x17b, 5), (0x180, 2), (0x182, 2), (0x184, 2), (0x186, 8), (0x18e, 4), (0x192, 6),
    (0x198, 5), (0x19d, 6), (0x1a3, 5), (0x1a8, 4), (0x1ac, 5), (0x1b1, 7), (0x1b8, 4), (0x1bc, 5),
    (0x1c1, 8), (0x1c9, 4), (0x1cd, 6), (0x1d3, 5), (0x1d8, 7), (0x1df, 5), (0x1e4, 2), (0x1e6, 2),
    (0x1e8, 8), (0x1f0, 5), (0x1f5, 8), (0x1fd, 5), (0x202, 5), (0x207, 2), (0x209, 4), (0x20d, 4),
    (0x211, 4), (0x215, 5), (0x21a, 5), (0x21f, 5), (0x224, 6), (0x22a, 3), (0x22d, 5), (0x232, 5),
    (0x237, 6), (0x23d, 5), (0x242, 3), (0x245, 3), (0x248, 3), (0x24b, 2), (0x24d, 3), (0x250, 2),
    (0x252, 2), (0x254, 2), (0x256, 4), (0x25a, 4), (0x25e, 5), (0x263, 5), (0x268, 5), (0x26d, 7),
    (0x274, 4), (0x278, 5), (0x27d, 8), (0x285, 5), (0x28a, 3), (0x28d, 3), (0x290, 5), (0x295, 4),
    (0x299, 5), (0x29e, 7), (0x2a5, 5), (0x2aa, 3), (0x2ad, 5)]
  relocs := [⟨0x38, .pc32, ".rodata", 1896⟩, ⟨0x5c, .pc32, ".rodata", 1900⟩,
    ⟨0x75, .plt32, "__sindf", (-4)⟩, ⟨0x89, .plt32, "__cosdf", (-4)⟩,
    ⟨0xb4, .pc32, ".rodata", 1996⟩, ⟨0xc7, .plt32, "__cosdf", (-4)⟩, ⟨0xce, .pc32, ".rodata", 1180⟩,
    ⟨0xe2, .plt32, "__sindf", (-4)⟩, ⟨0xf3, .pc32, ".rodata", 1996⟩,
    ⟨0x106, .plt32, "__cosdf", (-4)⟩, ⟨0x118, .pc32, ".rodata", 2004⟩,
    ⟨0x127, .plt32, "__sindf", (-4)⟩, ⟨0x12f, .pc32, ".rodata", 1180⟩,
    ⟨0x146, .plt32, "__cosdf", (-4)⟩, ⟨0x14e, .pc32, ".rodata", 1180⟩,
    ⟨0x162, .pc32, ".rodata", 2004⟩, ⟨0x18a, .pc32, ".rodata", 2012⟩,
    ⟨0x199, .plt32, "__cosdf", (-4)⟩, ⟨0x1ad, .plt32, "__sindf", (-4)⟩,
    ⟨0x1b4, .pc32, ".rodata", 1180⟩, ⟨0x1c5, .pc32, ".rodata", 2012⟩,
    ⟨0x1d4, .plt32, "__cosdf", (-4)⟩, ⟨0x1db, .pc32, ".rodata", 1180⟩,
    ⟨0x1ec, .pc32, ".rodata", 2020⟩, ⟨0x1f9, .pc32, ".rodata", 2020⟩,
    ⟨0x220, .plt32, "__rem_pio2f", (-4)⟩, ⟨0x22e, .plt32, "__sindf", (-4)⟩,
    ⟨0x23e, .plt32, "__cosdf", (-4)⟩, ⟨0x270, .pc32, ".rodata", 1180⟩,
    ⟨0x281, .pc32, ".rodata", 1180⟩, ⟨0x2a1, .pc32, ".rodata", 1180⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x8 (.node 0x13 (.node 0x2f (.node 0x6a (.node 0xff
    (.node 0x232 .nil .nil) .nil) (.node 0x192 .nil .nil)) (.node 0xae (.node 0x14a
    (.node 0x26d .nil .nil) .nil) (.node 0x1e6 .nil .nil))) (.node 0x52 (.node 0x91 (.node 0x120
    (.node 0x250 .nil .nil) .nil) (.node 0x1bc .nil .nil)) (.node 0xd8 (.node 0x173
    (.node 0x295 .nil .nil) .nil) (.node 0x20d .nil .nil)))) (.node 0x20 (.node 0x41 (.node 0x7f
    (.node 0x110 (.node 0x245 .nil .nil) .nil) (.node 0x1a8 .nil .nil)) (.node 0xc0 (.node 0x15e
    (.node 0x285 .nil .nil) .nil) (.node 0x1fd .nil .nil))) (.node 0x58 (.node 0xa1 (.node 0x139
    (.node 0x25a .nil .nil) .nil) (.node 0x1d3 .nil .nil)) (.node 0xea (.node 0x182
    (.node 0x2aa .nil .nil) .nil) (.node 0x21f .nil .nil))))) (.node 0xb (.node 0x17 (.node 0x34
    (.node 0x74 (.node 0x10a (.node 0x23d .nil .nil) .nil) (.node 0x19d .nil .nil)) (.node 0xb8
    (.node 0x155 (.node 0x278 .nil .nil) .nil) (.node 0x1f0 .nil .nil))) (.node 0x55 (.node 0x96
    (.node 0x12b (.node 0x254 .nil .nil) .nil) (.node 0x1c9 .nil .nil)) (.node 0xe1 (.node 0x17b
    (.node 0x29e .nil .nil) .nil) (.node 0x215 .nil .nil)))) (.node 0x27 (.node 0x4d (.node 0x88
    (.node 0x114 (.node 0x24b .nil .nil) .nil) (.node 0x1b1 .nil .nil)) (.node 0xcb (.node 0x168
    (.node 0x28d .nil .nil) .nil) (.node 0x207 .nil .nil))) (.node 0x62 (.node 0xaa (.node 0x141
    (.node 0x263 .nil .nil) .nil) (.node 0x1df .nil .nil)) (.node 0xf7 (.node 0x186 .nil .nil)
    (.node 0x22a .nil .nil)))))) (.node 0x6 (.node 0xa (.node 0x14 (.node 0x32 (.node 0x6e
    (.node 0x105 (.node 0x237 .nil .nil) .nil) (.node 0x198 .nil .nil)) (.node 0xb0 (.node 0x152
    (.node 0x274 .nil .nil) .nil) (.node 0x1e8 .nil .nil))) (.node 0x53 (.node 0x93 (.node 0x126
    (.node 0x252 .nil .nil) .nil) (.node 0x1c1 .nil .nil)) (.node 0xdd (.node 0x177
    (.node 0x299 .nil .nil) .nil) (.node 0x211 .nil .nil)))) (.node 0x22 (.node 0x47 (.node 0x84
    (.node 0x112 (.node 0x248 .nil .nil) .nil) (.node 0x1ac .nil .nil)) (.node 0xc6 (.node 0x166
    (.node 0x28a .nil .nil) .nil) (.node 0x202 .nil .nil))) (.node 0x60 (.node 0xa5 (.node 0x13c
    (.node 0x25e .nil .nil) .nil) (.node 0x1d8 .nil .nil)) (.node 0xef (.node 0x184
    (.node 0x2ad .nil .nil) .nil) (.node 0x224 .nil .nil))))) (.node 0x10 (.node 0x1b (.node 0x3c
    (.node 0x79 (.node 0x10c (.node 0x242 .nil .nil) .nil) (.node 0x1a3 .nil .nil)) (.node 0xbc
    (.node 0x159 (.node 0x27d .nil .nil) .nil) (.node 0x1f5 .nil .nil))) (.node 0x57 (.node 0x9b
    (.node 0x133 (.node 0x256 .nil .nil) .nil) (.node 0x1cd .nil .nil)) (.node 0xe6 (.node 0x180
    (.node 0x2a5 .nil .nil) .nil) (.node 0x21a .nil .nil)))) (.node 0x29 (.node 0x51 (.node 0x8d
    (.node 0x11c (.node 0x24d .nil .nil) .nil) (.node 0x1b8 .nil .nil)) (.node 0xd2 (.node 0x16d
    (.node 0x290 .nil .nil) .nil) (.node 0x209 .nil .nil))) (.node 0x66 (.node 0xac (.node 0x145
    (.node 0x268 .nil .nil) .nil) (.node 0x1e4 .nil .nil)) (.node 0xfb (.node 0x18e .nil .nil)
    (.node 0x22d .nil .nil)))))))
  firsts := (.node 0x0 (.node 0xc (.node 0x11 (.node 0x1d (.node 0x35 (.node 0x65 .nil .nil)
    (.node 0x92 .nil .nil)) (.node 0x49 (.node 0x7a .nil .nil) .nil)) (.node 0x28 (.node 0x41
    (.node 0x70 .nil .nil) .nil) (.node 0x57 (.node 0x86 .nil .nil) .nil))) (.node 0x15
    (.node 0x22 (.node 0x3a (.node 0x6c .nil .nil) .nil) (.node 0x53 (.node 0x7f .nil .nil) .nil))
    (.node 0x2e (.node 0x45 (.node 0x74 .nil .nil) .nil) (.node 0x5d
    (.node 0x8a .nil .nil) .nil)))) (.node 0xe (.node 0x12 (.node 0x1f (.node 0x36
    (.node 0x68 .nil .nil) (.node 0x99 .nil .nil)) (.node 0x4f (.node 0x7c .nil .nil) .nil))
    (.node 0x2b (.node 0x42 (.node 0x72 .nil .nil) .nil) (.node 0x5b
    (.node 0x88 .nil .nil) .nil))) (.node 0x1b (.node 0x26 (.node 0x3c
    (.node 0x6e .nil .nil) .nil) (.node 0x55 (.node 0x82 .nil .nil) .nil)) (.node 0x30 (.node 0x46
    (.node 0x76 .nil .nil) .nil) (.node 0x61 (.node 0x8d .nil .nil) .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1] (.node [3, 1] (.node [3] (.node [2, 3] (.node [2]
    (.node [2, 1, 0] .nil .nil) (.node [2, 2, 2, 2, 1, 1, 0] .nil .nil)) (.node [2, 2, 2, 1, 2, 3]
    (.node [2, 3] .nil .nil) .nil)) (.node [2, 3, 1] (.node [0] (.node [3, 0] .nil .nil) .nil)
    (.node [2, 3, 3, 1] (.node [2, 1] .nil .nil) .nil))) (.node [2, 3, 3, 3, 3, 3]
    (.node [2, 1, 2, 3] (.node [1, 0] (.node [2, 0] .nil .nil) .nil) (.node [3, 0]
    (.node [2, 2, 3] .nil .nil) .nil)) (.node [2, 1] (.node [3] (.node [3, 1] .nil .nil) .nil)
    (.node [3, 2, 1, 3] (.node [1, 1, 0] .nil .nil) .nil)))) (.node [3, 2, 1] (.node [1, 1, 1]
    (.node [2, 1, 3] (.node [2, 1, 2, 3] (.node [3, 2, 1, 3] .nil .nil)
    (.node [2, 1, 1, 0] .nil .nil)) (.node [2, 2, 1, 0] (.node [2, 2, 3] .nil .nil) .nil))
    (.node [3, 3, 1] (.node [2, 2, 1] (.node [3, 0] .nil .nil) .nil) (.node [2, 1]
    (.node [2, 1] .nil .nil) .nil))) (.node [3, 0] (.node [1, 0] (.node [2, 3, 2, 1, 3]
    (.node [2, 1] .nil .nil) .nil) (.node [3, 1] (.node [2, 2, 2, 1] .nil .nil) .nil))
    (.node [2, 3, 2, 1, 3] (.node [2, 1, 3] (.node [3, 1, 1, 0] .nil .nil) .nil)
    (.node [2, 1, 2, 3] (.node [1, 2, 2, 1, 0] .nil .nil) .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0afff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81fec0ffff (.node 0x6dff81ffc0afdf .nil .nil) (.node 0x6dff81fcc0efff .nil .nil))
    (.node 0x6dff81fcc0ffff (.node 0x6dff81ffc0ff7f .nil .nil) .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81fec0ffff (.node 0x6dff81ff40ffff .nil .nil) .nil) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0efff .nil .nil) .nil))) (.node 0x6dff81ffc0afd7 (.node 0x6dff81fec0ffff
    (.node 0x6dff81ffc0afdf (.node 0x6dff81fec0ffff .nil .nil) .nil) (.node 0x6dff81ff40ffff
    (.node 0x6dff81ffc0bfff .nil .nil) .nil)) (.node 0x6dff81fec0ffff (.node 0x6dff81ff40ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ff40ffff
    (.node 0x6dff81ffc0efff .nil .nil) .nil)))) (.node 0x6dff81fec0afff (.node 0x6dff81ffc0afff
    (.node 0x6dff81ff40ffff (.node 0x6dff81fec0ffff (.node 0x6dff81ff40ffff .nil .nil)
    (.node 0x6dff81ffc0efff .nil .nil)) (.node 0x6dff81fdc0afdf
    (.node 0x6dff81ff40efff .nil .nil) .nil)) (.node 0x6dff81fec0ffff (.node 0x6dff81fec0ffff
    (.node 0x6dff81ff40ffff .nil .nil) .nil) (.node 0x6dff81ff40ffff
    (.node 0x6dff81ffc0efff .nil .nil) .nil))) (.node 0x6dff81ffc0afff (.node 0x6dff81ffc0afdf
    (.node 0x6dff81fec0ffff (.node 0x6dff81ff40ffff .nil .nil) .nil) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffe .nil .nil) .nil)) (.node 0x6dff81fec0ffff (.node 0x6dff81ff40ffff
    (.node 0x6dff81ffc0afd7 .nil .nil) .nil) (.node 0x6dff81fec0ffff
    (.node 0x6dff81ffc0efff .nil .nil) .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 153) (xorpsXmmM128Effect (π.pc code 153) 7 0 (.rip (π.rel32 code 30))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 153) (ForAllInputs (DataAlignedLoadPre (π.pc code 153) (fun s => AddrMode.addr (.rip (π.rel32 code 30)) s ((π.pc code 153) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 153) 7 0 (.rip (π.rel32 code 30))) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.exec (π.pc code 154) (ForAllInputs (DataStorePre (π.pc code 154) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 154) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 154) 5 0 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 155) (ForAllInputs (DataStorePre (π.pc code 155) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 155) + BitVec.ofNat 64 3)) 4)) (movM32R32Effect (π.pc code 155) 14 (.base 3 .none)) (Reg.operands [.gpr 14, .gpr 3] [])) #v[14, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 146) (movssXmmM32Effect (π.pc code 146) 8 1 (.rip (π.rel32 code 29))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 146) (ForAllInputs (DataLoadPre (π.pc code 146) (fun s => AddrMode.addr (.rip (π.rel32 code 29)) s ((π.pc code 146) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 146) 8 1 (.rip (π.rel32 code 29))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 147) (movdXmmR32Effect (π.pc code 147) 5 2 14) (EffectPart.reads (.reg (.xmm 2)) [.gpr 14] []) (.reg (.xmm 2))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (movdXmmR32Effect (π.pc code 147) 5 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 148) (xorpsXmmXmmEffect (π.pc code 148) 3 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1] []) (.reg (.xmm 2))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (xorpsXmmXmmEffect (π.pc code 148) 3 2 1) (Reg.operands [.xmm 2, .xmm 1] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 149) (xorpsXmmXmmEffect (π.pc code 149) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1] []) (.reg (.xmm 0))) #v[23, 55]
    (.letOp (n := 62) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (xorpsXmmXmmEffect (π.pc code 149) 3 0 1) (Reg.operands [.xmm 0, .xmm 1] [])) #v[23, 55]
    (.letOp (n := 63) (.exec (π.pc code 150) (ForAllInputs (DataStorePre (π.pc code 150) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 150) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 150) 5 2 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 2, .gpr 5] [])) #v[59, 5]
    (.letOp (n := 64) (.exec (π.pc code 151) (ForAllInputs (DataStorePre (π.pc code 151) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 151) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 151) 4 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[61, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 55), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 141) (ForAllInputs (DataStorePre (π.pc code 141) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 141) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 141) 5 0 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[23, 5]
    (.letOp (n := 56) (.out (π.pc code 142) (movdXmmR32Effect (π.pc code 142) 5 0 14) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14] []) (.reg (.xmm 0))) #v[14]
    (.letOp (n := 57) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (movdXmmR32Effect (π.pc code 142) 5 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 58) (.out (π.pc code 143) (xorpsXmmM128Effect (π.pc code 143) 7 0 (.rip (π.rel32 code 28))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[56]
    (.letOp (n := 59) (.exec (π.pc code 143) (ForAllInputs (DataAlignedLoadPre (π.pc code 143) (fun s => AddrMode.addr (.rip (π.rel32 code 28)) s ((π.pc code 143) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 143) 7 0 (.rip (π.rel32 code 28))) (Reg.operands [.xmm 0] [])) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 144) (ForAllInputs (DataStorePre (π.pc code 144) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 144) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 144) 4 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[58, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 138) (ForAllInputs (DataStorePre (π.pc code 138) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 138) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 138) 14 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 14, .gpr 5] [])) #v[14, 5]
    (.letOp (n := 56) (.exec (π.pc code 139) (ForAllInputs (DataStorePre (π.pc code 139) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 139) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 139) 4 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 136) (testR32R32Effect (π.pc code 136) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (testR32R32Effect (π.pc code 136) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 48, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 134) (cmpR32Imm8Effect (π.pc code 134) 3 0 0x2) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (cmpR32Imm8Effect (π.pc code 134) 3 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 47, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 130) (movR32R32Effect (π.pc code 130) 3 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (movR32R32Effect (π.pc code 130) 3 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 131) (andR32Imm8Effect (π.pc code 131) 3 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (andR32Imm8Effect (π.pc code 131) 3 0 0x3) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 132) (cmpR32Imm8Effect (π.pc code 132) 3 0 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (cmpR32Imm8Effect (π.pc code 132) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 46, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 43, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 127) (movdR32XmmEffect (π.pc code 127) 5 14 0) (EffectPart.reads (.reg (.gpr 14)) [.xmm 0] []) (.reg (.gpr 14))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (movdR32XmmEffect (π.pc code 127) 5 14 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 128) (movsdXmmM64Effect (π.pc code 128) 6 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 128) (ForAllInputs (DataLoadPre (π.pc code 128) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 128) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 128) 6 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 129) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 130)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 129) (ForAllInputs (DataPushPre (π.pc code 129))) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 130)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 130⟩) #v[]
    (.terminate (.call ⟨.fn "__cosdf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 42, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 124) (movsdXmmM64Effect (π.pc code 124) 6 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 124) (ForAllInputs (DataLoadPre (π.pc code 124) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 124) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 124) 6 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 125) (movR32R32Effect (π.pc code 125) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (movR32R32Effect (π.pc code 125) 3 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 126) (callEffect (fun _ => (π.sym "__sindf")) (π.pc code 127)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 126) (ForAllInputs (DataPushPre (π.pc code 126))) (callEffect (fun _ => (π.sym "__sindf")) (π.pc code 127)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 127⟩) #v[]
    (.terminate (.call ⟨.fn "__sindf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 41, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 122) (leaR64Effect (π.pc code 122) 7 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (leaR64Effect (π.pc code 122) 7 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 123) (callEffect (fun _ => (π.sym "__rem_pio2f")) (π.pc code 124)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 123) (ForAllInputs (DataPushPre (π.pc code 123))) (callEffect (fun _ => (π.sym "__rem_pio2f")) (π.pc code 124)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 124⟩) #v[]
    (.terminate (.call ⟨.fn "__rem_pio2f", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 40, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 118) (subssXmmXmmEffect (π.pc code 118) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 118) (subssXmmXmmEffect (π.pc code 118) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 118) (FpMasked (fun s => s.RIP = (π.pc code 118))) (subssXmmXmmEffect (π.pc code 118) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.letOp (n := 58) (.exec (π.pc code 119) (ForAllInputs (DataStorePre (π.pc code 119) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 119) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 119) 4 0 (.base 6 .none)) (Reg.operands [.xmm 0, .gpr 6] [])) #v[56, 6]
    (.letOp (n := 59) (.exec (π.pc code 120) (ForAllInputs (DataStorePre (π.pc code 120) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 120) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 120) 4 0 (.base 7 .none)) (Reg.operands [.xmm 0, .gpr 7] [])) #v[56, 7]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (cmpEaxImm32Effect (π.pc code 116) 0x7f7fffff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 116) (cmpEaxImm32Effect (π.pc code 116) 0x7f7fffff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (cmpEaxImm32Effect (π.pc code 116) 0x7f7fffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 114) (subsdXmmM64Effect (π.pc code 114) 8 1 (.rip (π.rel32 code 24))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 114) (subsdXmmM64Effect (π.pc code 114) 8 1 (.rip (π.rel32 code 24))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 114) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 114) (fun s => AddrMode.addr (.rip (π.rel32 code 24)) s ((π.pc code 114) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (π.pc code 114) 8 1 (.rip (π.rel32 code 24))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 112) (addsdXmmM64Effect (π.pc code 112) 8 1 (.rip (π.rel32 code 23))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 112) (addsdXmmM64Effect (π.pc code 112) 8 1 (.rip (π.rel32 code 23))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 112) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 112) (fun s => AddrMode.addr (.rip (π.rel32 code 23)) s ((π.pc code 112) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 112) 8 1 (.rip (π.rel32 code 23))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 110) (testR32R32Effect (π.pc code 110) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (testR32R32Effect (π.pc code 110) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 36, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (xorpsXmmM128Effect (π.pc code 108) 7 0 (.rip (π.rel32 code 22))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 108) (ForAllInputs (DataAlignedLoadPre (π.pc code 108) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 108) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 108) 7 0 (.rip (π.rel32 code 22))) (Reg.operands [.xmm 0] [])) #v[23]
    (.terminate (.br ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 104) (subsdXmmM64Effect (π.pc code 104) 8 1 (.rip (π.rel32 code 20))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 104) (subsdXmmM64Effect (π.pc code 104) 8 1 (.rip (π.rel32 code 20))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 104) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 104) (fun s => AddrMode.addr (.rip (π.rel32 code 20)) s ((π.pc code 104) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (π.pc code 104) 8 1 (.rip (π.rel32 code 20))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.letOp (n := 58) (.out (π.pc code 105) (movapdXmmXmmEffect (π.pc code 105) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[56]
    (.letOp (n := 59) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (movapdXmmXmmEffect (π.pc code 105) 4 0 1) (Reg.operands [.xmm 1] [])) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 106) (ForAllInputs (DataStorePre (π.pc code 106) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 106) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 106) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[56, 4]
    (.letOp (n := 61) (.out (π.pc code 107) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 108)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 107) (ForAllInputs (DataPushPre (π.pc code 107))) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 108)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 108⟩) #v[]
    (.terminate (.call ⟨.fn "__cosdf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 33, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 101) (xorpsXmmM128Effect (π.pc code 101) 7 0 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 101) (ForAllInputs (DataAlignedLoadPre (π.pc code 101) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 101) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 101) 7 0 (.rip (π.rel32 code 19))) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.exec (π.pc code 102) (ForAllInputs (DataStorePre (π.pc code 102) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 102) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 102) 4 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 97) (movsdXmmM64Effect (π.pc code 97) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 97) (ForAllInputs (DataLoadPre (π.pc code 97) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 97) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 97) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 98) (ForAllInputs (DataStorePre (π.pc code 98) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 98) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 98) 5 0 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[23, 5]
    (.letOp (n := 58) (.out (π.pc code 99) (movapdXmmXmmEffect (π.pc code 99) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (movapdXmmXmmEffect (π.pc code 99) 4 0 1) (Reg.operands [.xmm 1] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 100) (callEffect (fun _ => (π.sym "__sindf")) (π.pc code 101)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 100) (ForAllInputs (DataPushPre (π.pc code 100))) (callEffect (fun _ => (π.sym "__sindf")) (π.pc code 101)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 101⟩) #v[]
    (.terminate (.call ⟨.fn "__sindf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 31, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (addsdXmmM64Effect (π.pc code 93) 8 1 (.rip (π.rel32 code 16))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 93) (addsdXmmM64Effect (π.pc code 93) 8 1 (.rip (π.rel32 code 16))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 93) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 93) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 93) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 93) 8 1 (.rip (π.rel32 code 16))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.letOp (n := 58) (.out (π.pc code 94) (movapdXmmXmmEffect (π.pc code 94) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[56]
    (.letOp (n := 59) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movapdXmmXmmEffect (π.pc code 94) 4 0 1) (Reg.operands [.xmm 1] [])) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 95) (ForAllInputs (DataStorePre (π.pc code 95) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 95) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 95) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[56, 4]
    (.letOp (n := 61) (.out (π.pc code 96) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 97)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 96) (ForAllInputs (DataPushPre (π.pc code 96))) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 97)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 97⟩) #v[]
    (.terminate (.call ⟨.fn "__cosdf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 30, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 91) (testR32R32Effect (π.pc code 91) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (testR32R32Effect (π.pc code 91) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 87) (pxorXmmXmmEffect (π.pc code 87) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (pxorXmmXmmEffect (π.pc code 87) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.out (π.pc code 88) (cvtss2sdXmmXmmEffect (π.pc code 88) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 88) (cvtss2sdXmmXmmEffect (π.pc code 88) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 39]
    (.letOp (n := 59) (.exec (π.pc code 88) (FpMasked (fun s => s.RIP = (π.pc code 88))) (cvtss2sdXmmXmmEffect (π.pc code 88) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 60) (.out (π.pc code 89) (cmpEaxImm32Effect (π.pc code 89) 0x40afeddf) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 61) (.out (π.pc code 89) (cmpEaxImm32Effect (π.pc code 89) 0x40afeddf) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (cmpEaxImm32Effect (π.pc code 89) 0x40afeddf) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.pure (condOp 7)) #v[60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 60), (19, 61), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 60), (19, 61), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 85) (cmpEaxImm32Effect (π.pc code 85) 0x40e231d5) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 85) (cmpEaxImm32Effect (π.pc code 85) 0x40e231d5) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (cmpEaxImm32Effect (π.pc code 85) 0x40e231d5) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (subsdXmmM64Effect (π.pc code 83) 8 1 (.rip (π.rel32 code 15))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 83) (subsdXmmM64Effect (π.pc code 83) 8 1 (.rip (π.rel32 code 15))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 83) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 83) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 83) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (π.pc code 83) 8 1 (.rip (π.rel32 code 15))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (movssXmmM32Effect (π.pc code 79) 8 2 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 79) (ForAllInputs (DataLoadPre (π.pc code 79) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 79) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 79) 8 2 (.rip (π.rel32 code 14))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 80) (xorpsXmmXmmEffect (π.pc code 80) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2] []) (.reg (.xmm 0))) #v[23, 55]
    (.letOp (n := 58) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (xorpsXmmXmmEffect (π.pc code 80) 3 0 2) (Reg.operands [.xmm 0, .xmm 2] [])) #v[23, 55]
    (.letOp (n := 59) (.exec (π.pc code 81) (ForAllInputs (DataStorePre (π.pc code 81) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 81) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 81) 4 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[57, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 57), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 73) (movssXmmM32Effect (π.pc code 73) 8 2 (.rip (π.rel32 code 12))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 73) (ForAllInputs (DataLoadPre (π.pc code 73) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 73) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 73) 8 2 (.rip (π.rel32 code 12))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 74) (movsdXmmM64Effect (π.pc code 74) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 74) (ForAllInputs (DataLoadPre (π.pc code 74) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 74) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 74) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 75) (xorpsXmmXmmEffect (π.pc code 75) 3 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2] []) (.reg (.xmm 0))) #v[23, 55]
    (.letOp (n := 60) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (xorpsXmmXmmEffect (π.pc code 75) 3 0 2) (Reg.operands [.xmm 0, .xmm 2] [])) #v[23, 55]
    (.letOp (n := 61) (.exec (π.pc code 76) (ForAllInputs (DataStorePre (π.pc code 76) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 76) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 76) 5 0 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[59, 5]
    (.letOp (n := 62) (.out (π.pc code 77) (movapdXmmXmmEffect (π.pc code 77) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movapdXmmXmmEffect (π.pc code 77) 4 0 1) (Reg.operands [.xmm 1] [])) #v[57]
    (.letOp (n := 64) (.out (π.pc code 78) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 79)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 78) (ForAllInputs (DataPushPre (π.pc code 78))) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 79)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 79⟩) #v[]
    (.terminate (.call ⟨.fn "__cosdf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 64), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 24, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (movapdXmmXmmEffect (π.pc code 70) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 56) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (movapdXmmXmmEffect (π.pc code 70) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 57) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 71) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 71) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[24, 4]
    (.letOp (n := 58) (.out (π.pc code 72) (callEffect (fun _ => (π.sym "__sindf")) (π.pc code 73)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 72) (ForAllInputs (DataPushPre (π.pc code 72))) (callEffect (fun _ => (π.sym "__sindf")) (π.pc code 73)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 73⟩) #v[]
    (.terminate (.call ⟨.fn "__sindf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 23, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (addsdXmmM64Effect (π.pc code 69) 8 1 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 69) (addsdXmmM64Effect (π.pc code 69) 8 1 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 69) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 69) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 69) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 69) 8 1 (.rip (π.rel32 code 10))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (movapdXmmXmmEffect (π.pc code 66) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (movapdXmmXmmEffect (π.pc code 66) 4 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 67) (testR32R32Effect (π.pc code 67) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 58) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (testR32R32Effect (π.pc code 67) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b19 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 16, RegMap.args (entryMap (live 19)) 55⟩)

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 60) (movsdXmmM64Effect (π.pc code 60) 8 1 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 60) (ForAllInputs (DataLoadPre (π.pc code 60) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 60) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 60) 8 1 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 61) (subsdXmmXmmEffect (π.pc code 61) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 61) (subsdXmmXmmEffect (π.pc code 61) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 39]
    (.letOp (n := 59) (.exec (π.pc code 61) (FpMasked (fun s => s.RIP = (π.pc code 61))) (subsdXmmXmmEffect (π.pc code 61) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 60) (.out (π.pc code 62) (movapdXmmXmmEffect (π.pc code 62) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (movapdXmmXmmEffect (π.pc code 62) 4 0 1) (Reg.operands [.xmm 1] [])) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 63) (ForAllInputs (DataStorePre (π.pc code 63) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 63) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 63) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[58, 4]
    (.letOp (n := 63) (.out (π.pc code 64) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 65)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 64) (ForAllInputs (DataPushPre (π.pc code 64))) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 65)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 65⟩) #v[]
    (.terminate (.call ⟨.fn "__cosdf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 58) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 58) 4 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 54) (movsdXmmM64Effect (π.pc code 54) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 54) (ForAllInputs (DataLoadPre (π.pc code 54) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 54) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 54) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 55) (ForAllInputs (DataStorePre (π.pc code 55) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 55) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 55) 5 0 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[23, 5]
    (.letOp (n := 58) (.out (π.pc code 56) (movapdXmmXmmEffect (π.pc code 56) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movapdXmmXmmEffect (π.pc code 56) 4 0 1) (Reg.operands [.xmm 1] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 57) (callEffect (fun _ => (π.sym "__sindf")) (π.pc code 58)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 57) (ForAllInputs (DataPushPre (π.pc code 57))) (callEffect (fun _ => (π.sym "__sindf")) (π.pc code 58)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 58⟩) #v[]
    (.terminate (.call ⟨.fn "__sindf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (xorpsXmmM128Effect (π.pc code 53) 7 0 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 53) (ForAllInputs (DataAlignedLoadPre (π.pc code 53) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 53) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 53) 7 0 (.rip (π.rel32 code 6))) (Reg.operands [.xmm 0] [])) #v[23]
    (.terminate (.br ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movsdXmmM64Effect (π.pc code 48) 8 1 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 48) (ForAllInputs (DataLoadPre (π.pc code 48) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 48) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 48) 8 1 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 49) (addsdXmmXmmEffect (π.pc code 49) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 49) (addsdXmmXmmEffect (π.pc code 49) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 39]
    (.letOp (n := 59) (.exec (π.pc code 49) (FpMasked (fun s => s.RIP = (π.pc code 49))) (addsdXmmXmmEffect (π.pc code 49) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 60) (.out (π.pc code 50) (movapdXmmXmmEffect (π.pc code 50) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (movapdXmmXmmEffect (π.pc code 50) 4 0 1) (Reg.operands [.xmm 1] [])) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 51) (ForAllInputs (DataStorePre (π.pc code 51) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 51) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 51) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[58, 4]
    (.letOp (n := 63) (.out (π.pc code 52) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 53)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 52) (ForAllInputs (DataPushPre (π.pc code 52))) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 53)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 53⟩) #v[]
    (.terminate (.call ⟨.fn "__cosdf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 15, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (testR32R32Effect (π.pc code 46) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (testR32R32Effect (π.pc code 46) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (cvtss2sdXmmXmmEffect (π.pc code 43) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 43) (cvtss2sdXmmXmmEffect (π.pc code 43) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 43) (FpMasked (fun s => s.RIP = (π.pc code 43))) (cvtss2sdXmmXmmEffect (π.pc code 43) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 44) (cmpEaxImm32Effect (π.pc code 44) 0x4016cbe3) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 59) (.out (π.pc code 44) (cmpEaxImm32Effect (π.pc code 44) 0x4016cbe3) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (cmpEaxImm32Effect (π.pc code 44) 0x4016cbe3) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.pure (condOp 7)) #v[58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (19, 59), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (19, 59), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (shrR32Effect (π.pc code 40) 3 2 31) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (shrR32Effect (π.pc code 40) 3 2 31) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 41) (cmpEaxImm32Effect (π.pc code 41) 0x407b53d1) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 58) (.out (π.pc code 41) (cmpEaxImm32Effect (π.pc code 41) 0x407b53d1) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (cmpEaxImm32Effect (π.pc code 41) 0x407b53d1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 38) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 38) 4 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movsdXmmM64Effect (π.pc code 34) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 34) (ForAllInputs (DataLoadPre (π.pc code 34) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 34) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 34) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 35) (ForAllInputs (DataStorePre (π.pc code 35) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 35) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 35) 5 0 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[23, 5]
    (.letOp (n := 58) (.out (π.pc code 36) (movapdXmmXmmEffect (π.pc code 36) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movapdXmmXmmEffect (π.pc code 36) 4 0 1) (Reg.operands [.xmm 1] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 37) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 38)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 37) (ForAllInputs (DataPushPre (π.pc code 37))) (callEffect (fun _ => (π.sym "__cosdf")) (π.pc code 38)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 62) (.const ⟨64, π.pc code 38⟩) #v[]
    (.terminate (.call ⟨.fn "__cosdf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 62) })))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movapdXmmXmmEffect (π.pc code 31) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movapdXmmXmmEffect (π.pc code 31) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 57) (.exec (π.pc code 32) (ForAllInputs (DataStorePre (π.pc code 32) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 32) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 32) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[24, 4]
    (.letOp (n := 58) (.out (π.pc code 33) (callEffect (fun _ => (π.sym "__sindf")) (π.pc code 34)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 33) (ForAllInputs (DataPushPre (π.pc code 33))) (callEffect (fun _ => (π.sym "__sindf")) (π.pc code 34)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 34⟩) #v[]
    (.terminate (.call ⟨.fn "__sindf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (pxorXmmXmmEffect (π.pc code 29) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (pxorXmmXmmEffect (π.pc code 29) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.out (π.pc code 30) (cvtss2sdXmmXmmEffect (π.pc code 30) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 30) (cvtss2sdXmmXmmEffect (π.pc code 30) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 39]
    (.letOp (n := 59) (.exec (π.pc code 30) (FpMasked (fun s => s.RIP = (π.pc code 30))) (cvtss2sdXmmXmmEffect (π.pc code 30) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (addssXmmM32Effect (π.pc code 27) 8 1 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 27) (addssXmmM32Effect (π.pc code 27) 8 1 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 27) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 27) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 27) + BitVec.ofNat 64 8)) 4))) (addssXmmM32Effect (π.pc code 27) 8 1 (.rip (π.rel32 code 1))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (addR64Imm8Effect (π.pc code 21) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (addR64Imm8Effect (π.pc code 21) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 22) (popR64Effect (π.pc code 22) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 22) (popR64Effect (π.pc code 22) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 22) (ForAllInputs (DataPopPre (π.pc code 22))) (popR64Effect (π.pc code 22) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 23) (popR64Effect (π.pc code 23) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 23) (popR64Effect (π.pc code 23) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 23) (ForAllInputs (DataPopPre (π.pc code 23))) (popR64Effect (π.pc code 23) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 24) (popR64Effect (π.pc code 24) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 24) (popR64Effect (π.pc code 24) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 24) (ForAllInputs (DataPopPre (π.pc code 24))) (popR64Effect (π.pc code 24) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 25) (popR64Effect (π.pc code 25) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 25) (popR64Effect (π.pc code 25) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 25) (ForAllInputs (DataPopPre (π.pc code 25))) (popR64Effect (π.pc code 25) 2 14) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 26) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[67]
    (.letOp (n := 70) (.out (π.pc code 26) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 26) (ForAllInputs (DataRetPre (π.pc code 26))) (retEffect) (Reg.operands [.gpr 4] [])) #v[67]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 70), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 66), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72) (some ⟨69, by decide⟩)))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 18) (ForAllInputs (DataStorePre (π.pc code 18) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 18) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 18) 5 0 (.base 5 (.d8 0x0))) (Reg.operands [.xmm 0, .gpr 5] [])) #v[23, 5]
    (.letOp (n := 56) (.exec (π.pc code 19) (ForAllInputs (DataStorePre (π.pc code 19) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 19) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 19) 6 (.base 3 .none) 0x3f800000) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 20) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 20) 6 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[24, 4]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (mulssXmmM32Effect (π.pc code 17) 8 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 17) (mulssXmmM32Effect (π.pc code 17) 8 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 17) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 17) + BitVec.ofNat 64 8)) 4))) (mulssXmmM32Effect (π.pc code 17) 8 1 (.rip (π.rel32 code 0))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (andR32Imm32Effect (π.pc code 14) 6 2 0x7ff00000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.out (π.pc code 14) (andR32Imm32Effect (π.pc code 14) 6 2 0x7ff00000) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (andR32Imm32Effect (π.pc code 14) 6 2 0x7ff00000) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 58) (.out (π.pc code 15) (movapsXmmXmmEffect (π.pc code 15) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 59) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movapsXmmXmmEffect (π.pc code 15) 3 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 60) (.pure (condOp 5)) #v[56]
    (.terminate (.condBr (Fin.last 60) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 56), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 56), (22, 22), (23, 23), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (cmpEaxImm32Effect (π.pc code 12) 0x397fffff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 12) (cmpEaxImm32Effect (π.pc code 12) 0x397fffff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (cmpEaxImm32Effect (π.pc code 12) 0x397fffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[4, 14]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[4, 14]
    (.letOp (n := 57) (.out (π.pc code 1) (movdR32XmmEffect (π.pc code 1) 4 2 0) (EffectPart.reads (.reg (.gpr 2)) [.xmm 0] []) (.reg (.gpr 2))) #v[23]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movdR32XmmEffect (π.pc code 1) 4 2 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[55, 12]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 61) (.out (π.pc code 3) (movR32R32Effect (π.pc code 3) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR32R32Effect (π.pc code 3) 2 0 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[59, 5]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[59, 5]
    (.letOp (n := 65) (.out (π.pc code 5) (andEaxImm32Effect (π.pc code 5) 0x7fffffff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (andEaxImm32Effect (π.pc code 5) 0x7fffffff) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 5 7) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 5 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[63, 3]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[63, 3]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 3 6) (EffectPart.reads (.reg (.gpr 3)) [.gpr 6] []) (.reg (.gpr 3))) #v[6]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 3 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 73) (.out (π.pc code 9) (subR64Imm8Effect (π.pc code 9) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (subR64Imm8Effect (π.pc code 9) 4 0x28) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 75) (.out (π.pc code 10) (cmpEaxImm32Effect (π.pc code 10) 0x3f490fda) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[65]
    (.letOp (n := 76) (.out (π.pc code 10) (cmpEaxImm32Effect (π.pc code 10) 0x3f490fda) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[65]
    (.letOp (n := 77) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (cmpEaxImm32Effect (π.pc code 10) 0x3f490fda) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 78) (.pure (condOp 7)) #v[75, 76]
    (.terminate (.condBr (Fin.last 78) ⟨.local 11, RegMap.args [(0, 65), (1, 1), (2, 57), (3, 71), (4, 73), (5, 67), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (19, 76), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩ ⟨.local 1, RegMap.args [(0, 65), (1, 1), (2, 57), (3, 71), (4, 73), (5, 67), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (19, 76), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) .nil .nil)
    (.node (b47 π) .nil .nil)) (.node (b23 π) (.node (b39 π) .nil .nil) .nil)) (.node (b11 π)
    (.node (b19 π) (.node (b35 π) .nil .nil) .nil) (.node (b27 π) (.node
    (b43 π) .nil .nil) .nil))) (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node
    (b33 π) .nil .nil) .nil) (.node (b25 π) (.node (b41 π) .nil .nil) .nil)) (.node (b13 π) (.node
    (b21 π) (.node (b37 π) .nil .nil) .nil) (.node (b29 π) (.node (b45 π) .nil .nil) .nil))))
    (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) .nil .nil) (.node
    (b48 π) .nil .nil)) (.node (b24 π) (.node (b40 π) .nil .nil) .nil)) (.node (b12 π) (.node
    (b20 π) (.node (b36 π) .nil .nil) .nil) (.node (b28 π) (.node (b44 π) .nil .nil) .nil)))
    (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node (b34 π) .nil .nil) .nil) (.node (b26 π)
    (.node (b42 π) .nil .nil) .nil)) (.node (b14 π) (.node (b22 π) (.node (b38 π) .nil .nil) .nil)
    (.node (b30 π) (.node (b46 π) .nil .nil) .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"sincosf", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x408050 : Nat := 0
noncomputable abbrev block_0x408072 : Nat := 1
noncomputable abbrev block_0x408079 : Nat := 2
noncomputable abbrev block_0x408084 : Nat := 3
noncomputable abbrev block_0x40808c : Nat := 4
noncomputable abbrev block_0x40809d : Nat := 5
noncomputable abbrev block_0x4080a8 : Nat := 6
noncomputable abbrev block_0x4080b2 : Nat := 7
noncomputable abbrev block_0x4080ba : Nat := 8
noncomputable abbrev block_0x4080c9 : Nat := 9
noncomputable abbrev block_0x4080dd : Nat := 10
noncomputable abbrev block_0x4080e3 : Nat := 11
noncomputable abbrev block_0x4080f1 : Nat := 12
noncomputable abbrev block_0x4080fc : Nat := 13
noncomputable abbrev block_0x408100 : Nat := 14
noncomputable abbrev block_0x40811b : Nat := 15
noncomputable abbrev block_0x408122 : Nat := 16
noncomputable abbrev block_0x408136 : Nat := 17
noncomputable abbrev block_0x40813f : Nat := 18
noncomputable abbrev block_0x40815a : Nat := 19
noncomputable abbrev block_0x40815c : Nat := 20
noncomputable abbrev block_0x408164 : Nat := 21
noncomputable abbrev block_0x40816c : Nat := 22
noncomputable abbrev block_0x40817b : Nat := 23
noncomputable abbrev block_0x40819a : Nat := 24
noncomputable abbrev block_0x4081ae : Nat := 25
noncomputable abbrev block_0x4081b8 : Nat := 26
noncomputable abbrev block_0x4081c3 : Nat := 27
noncomputable abbrev block_0x4081d2 : Nat := 28
noncomputable abbrev block_0x4081d6 : Nat := 29
noncomputable abbrev block_0x4081ed : Nat := 30
noncomputable abbrev block_0x408201 : Nat := 31
noncomputable abbrev block_0x408211 : Nat := 32
noncomputable abbrev block_0x408228 : Nat := 33
noncomputable abbrev block_0x408234 : Nat := 34
noncomputable abbrev block_0x408238 : Nat := 35
noncomputable abbrev block_0x408245 : Nat := 36
noncomputable abbrev block_0x408252 : Nat := 37
noncomputable abbrev block_0x408259 : Nat := 38
noncomputable abbrev block_0x40826a : Nat := 39
noncomputable abbrev block_0x408274 : Nat := 40
noncomputable abbrev block_0x408282 : Nat := 41
noncomputable abbrev block_0x408292 : Nat := 42
noncomputable abbrev block_0x40829d : Nat := 43
noncomputable abbrev block_0x4082a2 : Nat := 44
noncomputable abbrev block_0x4082a6 : Nat := 45
noncomputable abbrev block_0x4082b3 : Nat := 46
noncomputable abbrev block_0x4082cd : Nat := 47
noncomputable abbrev block_0x4082ee : Nat := 48

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 49 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 49 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.sincosf
