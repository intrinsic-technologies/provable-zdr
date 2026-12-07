/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_4005f0

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x80, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x85, 0xE8, 0x02, 0x00, 0x00, 0x55, 0x41, 0x57,
    0x41, 0x56, 0x53, 0x48, 0x83, 0xEC, 0x28, 0x80, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x01, 0x0F, 0x85,
    0xB5, 0x02, 0x00, 0x00, 0x48, 0x8B, 0x1D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xDB, 0x74, 0x28,
    0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x74, 0x24, 0x18,
    0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBB, 0x10, 0x00, 0x00, 0x00, 0x41, 0xBE, 0x08,
    0x00, 0x00, 0x00, 0x40, 0xB5, 0x01, 0x48, 0xC7, 0xC0, 0x80, 0x10, 0x45, 0x00, 0x0F, 0x1F, 0x00,
    0x40, 0xF6, 0xC5, 0x01, 0x74, 0x1A, 0x40, 0xB5, 0x01, 0x48, 0x85, 0xC0, 0x74, 0x52, 0x48, 0x3D,
    0x88, 0x10, 0x45, 0x00, 0x74, 0x4A, 0x4C, 0x8D, 0x78, 0x04, 0xEB, 0x1A, 0x0F, 0x1F, 0x40, 0x00,
    0x49, 0x89, 0xC7, 0x48, 0x83, 0xFB, 0x18, 0x74, 0x58, 0x48, 0x8D, 0x83, 0x80, 0x10, 0x45, 0x00,
    0x48, 0x83, 0xC3, 0x04, 0x31, 0xED, 0x48, 0x63, 0x38, 0xC7, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0x4C,
    0x89, 0xF8, 0x48, 0x85, 0xFF, 0x78, 0xB9, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xF8, 0xEB,
    0xAF, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x49, 0x83, 0xFE, 0x10, 0x75, 0x0B, 0x45, 0x31, 0xFF, 0x48, 0x83, 0xFB, 0x18, 0x75, 0xBA, 0xEB,
    0x10, 0x49, 0x8D, 0x86, 0x80, 0x10, 0x45, 0x00, 0x49, 0x83, 0xC6, 0x04, 0x45, 0x31, 0xFF, 0xEB,
    0xB5, 0x48, 0x63, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0xFF, 0xFF,
    0xFF, 0xFF, 0x48, 0x85, 0xFF, 0x78, 0x05, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x80, 0x3D, 0x00, 0x00,
    0x00, 0x00, 0x01, 0x0F, 0x85, 0xE0, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00,
    0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x00, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85,
    0xC0, 0x78, 0x13, 0x48, 0x89, 0xC7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x28, 0x5B,
    0x41, 0x5E, 0x41, 0x5F, 0x5D, 0xC3, 0x48, 0x8D, 0x5C, 0x24, 0x08, 0x4C, 0x8D, 0x74, 0x24, 0x18,
    0xEB, 0x18, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x79, 0xC9, 0x48, 0x83, 0xF8, 0xFE, 0x75, 0x15,
    0xEB, 0xC9, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x85, 0xC0, 0x74, 0xDB, 0x48, 0xC7, 0x44, 0x24, 0x08, 0x01, 0x00, 0x00, 0x00, 0x48, 0xC7,
    0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x44, 0x24, 0x20, 0x00, 0x00, 0x00, 0x00,
    0x48, 0xC7, 0x44, 0x24, 0x18, 0x00, 0x00, 0x00, 0x00, 0x31, 0xFF, 0x48, 0x89, 0xDE, 0x4C, 0x89,
    0xF2, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0xFC, 0x75, 0xC4, 0x48, 0x8B, 0x44, 0x24,
    0x18, 0x48, 0x8B, 0x4C, 0x24, 0x20, 0x48, 0x89, 0x4C, 0x24, 0x10, 0x48, 0x89, 0x44, 0x24, 0x08,
    0xEB, 0xC5]
  instrs := [(0x0, 7), (0x7, 6), (0xd, 1), (0xe, 2), (0x10, 2), (0x12, 1), (0x13, 4), (0x17, 7),
    (0x1e, 6), (0x24, 7), (0x2b, 3), (0x2e, 2), (0x30, 3), (0x33, 5), (0x38, 11), (0x43, 8),
    (0x4b, 5), (0x50, 3), (0x53, 5), (0x58, 5), (0x5d, 6), (0x63, 3), (0x66, 7), (0x6d, 3),
    (0x70, 4), (0x74, 2), (0x76, 3), (0x79, 3), (0x7c, 2), (0x7e, 6), (0x84, 2), (0x86, 4),
    (0x8a, 2), (0x90, 3), (0x93, 4), (0x97, 2), (0x99, 7), (0xa0, 4), (0xa4, 2), (0xa6, 3),
    (0xa9, 6), (0xaf, 3), (0xb2, 3), (0xb5, 2), (0xb7, 5), (0xbc, 3), (0xbf, 2), (0xd0, 4),
    (0xd4, 2), (0xd6, 3), (0xd9, 4), (0xdd, 2), (0xdf, 2), (0xe1, 7), (0xe8, 4), (0xec, 3),
    (0xef, 2), (0xf1, 7), (0xf8, 10), (0x102, 3), (0x105, 2), (0x107, 5), (0x10c, 7), (0x113, 6),
    (0x119, 7), (0x120, 7), (0x127, 7), (0x12e, 7), (0x135, 7), (0x13c, 7), (0x143, 7), (0x14a, 7),
    (0x151, 7), (0x158, 7), (0x15f, 7), (0x166, 7), (0x16d, 7), (0x174, 7), (0x17b, 7), (0x182, 7),
    (0x189, 7), (0x190, 7), (0x197, 7), (0x19e, 7), (0x1a5, 7), (0x1ac, 7), (0x1b3, 7), (0x1ba, 7),
    (0x1c1, 7), (0x1c8, 7), (0x1cf, 7), (0x1d6, 7), (0x1dd, 7), (0x1e4, 7), (0x1eb, 7), (0x1f2, 7),
    (0x1f9, 7), (0x200, 7), (0x207, 7), (0x20e, 7), (0x215, 7), (0x21c, 7), (0x223, 7), (0x22a, 7),
    (0x231, 7), (0x238, 7), (0x23f, 7), (0x246, 7), (0x24d, 7), (0x254, 7), (0x25b, 7), (0x262, 7),
    (0x269, 7), (0x270, 7), (0x277, 7), (0x27e, 7), (0x285, 7), (0x28c, 7), (0x293, 7), (0x29a, 7),
    (0x2a1, 7), (0x2a8, 7), (0x2af, 7), (0x2b6, 7), (0x2bd, 7), (0x2c4, 7), (0x2cb, 7), (0x2d2, 7),
    (0x2d9, 5), (0x2de, 3), (0x2e1, 2), (0x2e3, 3), (0x2e6, 5), (0x2eb, 4), (0x2ef, 1), (0x2f0, 2),
    (0x2f2, 2), (0x2f4, 1), (0x2f5, 1), (0x2f6, 5), (0x2fb, 5), (0x300, 2), (0x310, 5), (0x315, 3),
    (0x318, 2), (0x31a, 4), (0x31e, 2), (0x320, 2), (0x330, 3), (0x333, 2), (0x335, 9), (0x33e, 9),
    (0x347, 9), (0x350, 9), (0x359, 2), (0x35b, 3), (0x35e, 3), (0x361, 5), (0x366, 4), (0x36a, 2),
    (0x36c, 5), (0x371, 5), (0x376, 5), (0x37b, 5), (0x380, 2)]
  relocs := [⟨0x2, .pc32, "*ABS*", 4513787⟩, ⟨0x19, .pc32, "*ABS*", 4513788⟩,
    ⟨0x27, .pc32, "*ABS*", 4526228⟩, ⟨0x34, .plt32, "f_400280", (-4)⟩,
    ⟨0x3b, .pc32, "*ABS*", 4526224⟩, ⟨0x54, .plt32, "f_400260", (-4)⟩,
    ⟨0xb8, .plt32, "f_400220", (-4)⟩, ⟨0xf4, .pc32, "*ABS*", 5574872⟩,
    ⟨0xfa, .pc32, "*ABS*", 5574868⟩, ⟨0x108, .plt32, "f_400220", (-4)⟩,
    ⟨0x10e, .pc32, "*ABS*", 5574875⟩, ⟨0x11b, .pc32, "*ABS*", 4526139⟩,
    ⟨0x122, .pc32, "*ABS*", 4526140⟩, ⟨0x129, .pc32, "*ABS*", 4526141⟩,
    ⟨0x130, .pc32, "*ABS*", 4526142⟩, ⟨0x137, .pc32, "*ABS*", 4526143⟩,
    ⟨0x13e, .pc32, "*ABS*", 4526144⟩, ⟨0x145, .pc32, "*ABS*", 4526145⟩,
    ⟨0x14c, .pc32, "*ABS*", 4526146⟩, ⟨0x153, .pc32, "*ABS*", 4526147⟩,
    ⟨0x15a, .pc32, "*ABS*", 4526148⟩, ⟨0x161, .pc32, "*ABS*", 4526149⟩,
    ⟨0x168, .pc32, "*ABS*", 4526150⟩, ⟨0x16f, .pc32, "*ABS*", 4526151⟩,
    ⟨0x176, .pc32, "*ABS*", 4526152⟩, ⟨0x17d, .pc32, "*ABS*", 4526153⟩,
    ⟨0x184, .pc32, "*ABS*", 4526154⟩, ⟨0x18b, .pc32, "*ABS*", 4526155⟩,
    ⟨0x192, .pc32, "*ABS*", 4526156⟩, ⟨0x199, .pc32, "*ABS*", 4526157⟩,
    ⟨0x1a0, .pc32, "*ABS*", 4526158⟩, ⟨0x1a7, .pc32, "*ABS*", 4526159⟩,
    ⟨0x1ae, .pc32, "*ABS*", 4526160⟩, ⟨0x1b5, .pc32, "*ABS*", 4526161⟩,
    ⟨0x1bc, .pc32, "*ABS*", 4526162⟩, ⟨0x1c3, .pc32, "*ABS*", 4526163⟩,
    ⟨0x1ca, .pc32, "*ABS*", 4526164⟩, ⟨0x1d1, .pc32, "*ABS*", 4526165⟩,
    ⟨0x1d8, .pc32, "*ABS*", 4526166⟩, ⟨0x1df, .pc32, "*ABS*", 4526167⟩,
    ⟨0x1e6, .pc32, "*ABS*", 4526168⟩, ⟨0x1ed, .pc32, "*ABS*", 4526169⟩,
    ⟨0x1f4, .pc32, "*ABS*", 4526170⟩, ⟨0x1fb, .pc32, "*ABS*", 4526171⟩,
    ⟨0x202, .pc32, "*ABS*", 4526172⟩, ⟨0x209, .pc32, "*ABS*", 4526173⟩,
    ⟨0x210, .pc32, "*ABS*", 4526174⟩, ⟨0x217, .pc32, "*ABS*", 4526175⟩,
    ⟨0x21e, .pc32, "*ABS*", 4526176⟩, ⟨0x225, .pc32, "*ABS*", 4526177⟩,
    ⟨0x22c, .pc32, "*ABS*", 4526178⟩, ⟨0x233, .pc32, "*ABS*", 4526179⟩,
    ⟨0x23a, .pc32, "*ABS*", 4526180⟩, ⟨0x241, .pc32, "*ABS*", 4526181⟩,
    ⟨0x248, .pc32, "*ABS*", 4526182⟩, ⟨0x24f, .pc32, "*ABS*", 4526183⟩,
    ⟨0x256, .pc32, "*ABS*", 4526184⟩, ⟨0x25d, .pc32, "*ABS*", 4526185⟩,
    ⟨0x264, .pc32, "*ABS*", 4526186⟩, ⟨0x26b, .pc32, "*ABS*", 4526187⟩,
    ⟨0x272, .pc32, "*ABS*", 4526188⟩, ⟨0x279, .pc32, "*ABS*", 4526189⟩,
    ⟨0x280, .pc32, "*ABS*", 4526190⟩, ⟨0x287, .pc32, "*ABS*", 4526191⟩,
    ⟨0x28e, .pc32, "*ABS*", 4526192⟩, ⟨0x295, .pc32, "*ABS*", 4526193⟩,
    ⟨0x29c, .pc32, "*ABS*", 4526194⟩, ⟨0x2a3, .pc32, "*ABS*", 4526195⟩,
    ⟨0x2aa, .pc32, "*ABS*", 4526196⟩, ⟨0x2b1, .pc32, "*ABS*", 4526197⟩,
    ⟨0x2b8, .pc32, "*ABS*", 4526198⟩, ⟨0x2bf, .pc32, "*ABS*", 4526199⟩,
    ⟨0x2c6, .pc32, "*ABS*", 4526200⟩, ⟨0x2cd, .pc32, "*ABS*", 4526201⟩,
    ⟨0x2d4, .pc32, "*ABS*", 4526202⟩, ⟨0x2da, .plt32, "f_4003d0", (-4)⟩,
    ⟨0x2e7, .plt32, "f_400220", (-4)⟩, ⟨0x311, .plt32, "f_4003d0", (-4)⟩,
    ⟨0x362, .plt32, "f_400330", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x7 (.node 0xe (.node 0x17 (.node 0x43 (.node 0x86 (.node 0x113
    (.node 0x2d2 .nil .nil) .nil) (.node 0x1f2 (.node 0x36a .nil .nil) .nil)) (.node 0xd0
    (.node 0x182 (.node 0x315 .nil .nil) .nil) (.node 0x262 .nil .nil))) (.node 0x6d (.node 0xa6
    (.node 0x14a (.node 0x2f0 .nil .nil) .nil) (.node 0x22a .nil .nil)) (.node 0xec (.node 0x1ba
    (.node 0x33e .nil .nil) .nil) (.node 0x29a .nil .nil)))) (.node 0x2e (.node 0x58 (.node 0x97
    (.node 0x12e (.node 0x2e3 .nil .nil) .nil) (.node 0x20e (.node 0x37b .nil .nil) .nil))
    (.node 0xdd (.node 0x19e (.node 0x320 .nil .nil) .nil) (.node 0x27e .nil .nil))) (.node 0x79
    (.node 0xb5 (.node 0x166 (.node 0x2f6 .nil .nil) .nil) (.node 0x246 .nil .nil)) (.node 0x102
    (.node 0x1d6 (.node 0x35b .nil .nil) .nil) (.node 0x2b6 .nil .nil))))) (.node 0x12 (.node 0x24
    (.node 0x50 (.node 0x90 (.node 0x120 (.node 0x2de .nil .nil) .nil) (.node 0x200
    (.node 0x371 .nil .nil) .nil)) (.node 0xd6 (.node 0x190 (.node 0x31a .nil .nil) .nil)
    (.node 0x270 .nil .nil))) (.node 0x74 (.node 0xaf (.node 0x158 (.node 0x2f4 .nil .nil) .nil)
    (.node 0x238 .nil .nil)) (.node 0xf1 (.node 0x1c8 (.node 0x350 .nil .nil) .nil)
    (.node 0x2a8 .nil .nil)))) (.node 0x33 (.node 0x63 (.node 0xa0 (.node 0x13c
    (.node 0x2eb .nil .nil) .nil) (.node 0x21c .nil .nil)) (.node 0xe1 (.node 0x1ac
    (.node 0x333 .nil .nil) .nil) (.node 0x28c .nil .nil))) (.node 0x7e (.node 0xbc (.node 0x174
    (.node 0x300 .nil .nil) .nil) (.node 0x254 .nil .nil)) (.node 0x107 (.node 0x1e4
    (.node 0x361 .nil .nil) .nil) (.node 0x2c4 .nil .nil)))))) (.node 0xd (.node 0x10 (.node 0x1e
    (.node 0x4b (.node 0x8a (.node 0x119 (.node 0x2d9 .nil .nil) .nil) (.node 0x1f9
    (.node 0x36c .nil .nil) .nil)) (.node 0xd4 (.node 0x189 (.node 0x318 .nil .nil) .nil)
    (.node 0x269 .nil .nil))) (.node 0x70 (.node 0xa9 (.node 0x151 (.node 0x2f2 .nil .nil) .nil)
    (.node 0x231 .nil .nil)) (.node 0xef (.node 0x1c1 (.node 0x347 .nil .nil) .nil)
    (.node 0x2a1 .nil .nil)))) (.node 0x30 (.node 0x5d (.node 0x99 (.node 0x135
    (.node 0x2e6 .nil .nil) .nil) (.node 0x215 (.node 0x380 .nil .nil) .nil)) (.node 0xdf
    (.node 0x1a5 (.node 0x330 .nil .nil) .nil) (.node 0x285 .nil .nil))) (.node 0x7c (.node 0xb7
    (.node 0x16d (.node 0x2fb .nil .nil) .nil) (.node 0x24d .nil .nil)) (.node 0x105 (.node 0x1dd
    (.node 0x35e .nil .nil) .nil) (.node 0x2bd .nil .nil))))) (.node 0x13 (.node 0x2b (.node 0x53
    (.node 0x93 (.node 0x127 (.node 0x2e1 .nil .nil) .nil) (.node 0x207
    (.node 0x376 .nil .nil) .nil)) (.node 0xd9 (.node 0x197 (.node 0x31e .nil .nil) .nil)
    (.node 0x277 .nil .nil))) (.node 0x76 (.node 0xb2 (.node 0x15f (.node 0x2f5 .nil .nil) .nil)
    (.node 0x23f .nil .nil)) (.node 0xf8 (.node 0x1cf (.node 0x359 .nil .nil) .nil)
    (.node 0x2af .nil .nil)))) (.node 0x38 (.node 0x66 (.node 0xa4 (.node 0x143
    (.node 0x2ef .nil .nil) .nil) (.node 0x223 .nil .nil)) (.node 0xe8 (.node 0x1b3
    (.node 0x335 .nil .nil) .nil) (.node 0x293 .nil .nil))) (.node 0x84 (.node 0xbf (.node 0x17b
    (.node 0x310 .nil .nil) .nil) (.node 0x25b .nil .nil)) (.node 0x10c (.node 0x1eb
    (.node 0x366 .nil .nil) .nil) (.node 0x2cb .nil .nil)))))))
  firsts := (.node 0x0 (.node 0x2 (.node 0xc (.node 0x1a (.node 0x2f (.node 0x8f .nil .nil) .nil)
    (.node 0x60 .nil .nil)) (.node 0x24 (.node 0x39 (.node 0x96 .nil .nil) .nil)
    (.node 0x85 .nil .nil))) (.node 0x13 (.node 0x1f (.node 0x34 (.node 0x93 .nil .nil) .nil)
    (.node 0x81 .nil .nil)) (.node 0x2c (.node 0x3e (.node 0x9e .nil .nil) .nil)
    (.node 0x8b .nil .nil)))) (.node 0x9 (.node 0xe (.node 0x1d (.node 0x31
    (.node 0x91 .nil .nil) .nil) (.node 0x80 .nil .nil)) (.node 0x27 (.node 0x3d
    (.node 0x98 .nil .nil) .nil) (.node 0x8a .nil .nil))) (.node 0x18 (.node 0x21 (.node 0x35
    (.node 0x94 .nil .nil) .nil) (.node 0x83 .nil .nil)) (.node 0x2d (.node 0x40
    (.node 0xa0 .nil .nil) .nil) (.node 0x8e .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def counts_b22_1 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

noncomputable def counts_b22 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ counts_b22_1

noncomputable def counts_b23_1 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

noncomputable def counts_b23 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ counts_b23_1

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 1] (.node [2, 2, 2, 2, 2, 2, 1] (.node [2, 3] (.node [2, 2, 1] (.node [2, 1]
    (.node [2, 1] .nil .nil) .nil) (.node counts_b23 .nil .nil)) (.node [2, 2, 2]
    (.node [2, 1, 2, 1] (.node [1, 1] .nil .nil) .nil) (.node [2, 3, 3, 3, 3] .nil .nil)))
    (.node [2, 2, 2, 2, 1] (.node [2, 0] (.node [0] (.node [0] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [3] (.node [2, 1] (.node [2, 1] .nil .nil) .nil)
    (.node [2, 2, 0] .nil .nil)))) (.node [2, 2, 1] (.node [1, 1, 2, 2, 3] (.node [2, 1]
    (.node [2, 2, 1] (.node [2, 1] .nil .nil) .nil) (.node [3] .nil .nil)) (.node [2, 1, 2, 2, 1]
    (.node [3] (.node [1, 1, 2, 2, 2, 3] .nil .nil) .nil) (.node [3] .nil .nil))) (.node [2, 1]
    (.node [2, 2, 1] (.node [2, 2, 2, 0] (.node [2, 1] .nil .nil) .nil) (.node [2, 3] .nil .nil))
    (.node [2, 0] (.node counts_b22 (.node [2, 2, 1, 1, 0] .nil .nil) .nil)
    (.node [3] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0ffff (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f37f (.node 0x6c00807fc0737f
    (.node 0x6c00807fc0737f (.node 0x6c00807fc0ffff .nil .nil) .nil)
    (.node 0x6c00807fc0f3ff .nil .nil)) (.node 0x6c00807fc0f35e (.node 0x6c00807fc0f37f
    (.node 0x6c00807fc0f33b .nil .nil) .nil) (.node 0x6c00807fc03fd7 .nil .nil)))
    (.node 0x6c00807fc03376 (.node 0x6c00807fc0737f (.node 0x6c00807fc0f37f
    (.node 0x6c00807fc03fd7 .nil .nil) .nil) (.node 0x6c00807fc0ffff .nil .nil))
    (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f3ff .nil .nil) .nil)
    (.node 0x6c00807fc0bff7 .nil .nil)))) (.node 0x6c00807fc0f377 (.node 0x6c00807fc0f33f
    (.node 0x6c00807fc0737f (.node 0x6c00807fc0737f (.node 0x6c00807fc0ffff .nil .nil) .nil)
    (.node 0x6c00807fc0f3ff .nil .nil)) (.node 0x6c00807fc0f37f (.node 0x6c00807fc0f3ff
    (.node 0x6c00807fc0f33b .nil .nil) .nil) (.node 0x6c00807fc0ffff .nil .nil)))
    (.node 0x6c00807fc0737f (.node 0x6c00807fc0737f (.node 0x6c00807fc0737e
    (.node 0x6c00807fc0f3ff .nil .nil) .nil) (.node 0x6c00807fc0f37f .nil .nil))
    (.node 0x6c00807fc0f37e (.node 0x6c00807fc0f3ff (.node 0x6c00807fc0f338 .nil .nil) .nil)
    (.node 0x6c00807fc0f3ff .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 160) (movR64M64Effect (π.pc code 160) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 160) (ForAllInputs (DataLoadPre (π.pc code 160) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 160) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 160) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 161) (movR64M64Effect (π.pc code 161) 1 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 161) (ForAllInputs (DataLoadPre (π.pc code 161) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 161) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 161) 1 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 162) (ForAllInputs (DataStorePre (π.pc code 162) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 162) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 162) 1 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 60) (.exec (π.pc code 163) (ForAllInputs (DataStorePre (π.pc code 163) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 163) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 163) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 36, RegMap.args [(0, 55), (1, 57), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 158) (cmpR64Imm8Effect (π.pc code 158) 0 0xfc) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (cmpR64Imm8Effect (π.pc code 158) 0 0xfc) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 152) (ForAllInputs (DataStorePre (π.pc code 152) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 152) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 152) (.sib 4 none 0 (.d8 0x20)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 153) (ForAllInputs (DataStorePre (π.pc code 153) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 153) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 153) (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 154) (xorR32R32Effect (π.pc code 154) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (xorR32R32Effect (π.pc code 154) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 155) (movR64R64Effect (π.pc code 155) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (movR64R64Effect (π.pc code 155) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 156) (movR64R64Effect (π.pc code 156) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (movR64R64Effect (π.pc code 156) 2 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.out (π.pc code 157) (callEffect (fun _ => (π.sym "f_400330")) (π.pc code 158)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 157) (ForAllInputs (DataPushPre (π.pc code 157))) (callEffect (fun _ => (π.sym "f_400330")) (π.pc code 158)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 158⟩) #v[]
    (.terminate (.call ⟨.fn "f_400330", RegMap.args [(0, 0), (1, 1), (2, 61), (3, 3), (4, 63), (5, 5), (6, 59), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 37, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 150) (ForAllInputs (DataStorePre (π.pc code 150) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 150) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 150) (.sib 4 none 0 (.d8 0x8)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 151) (ForAllInputs (DataStorePre (π.pc code 151) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 151) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 151) (.sib 4 none 0 (.d8 0x10)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 36, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 148) (testR64R64Effect (π.pc code 148) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (testR64R64Effect (π.pc code 148) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b33 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 27, RegMap.args (entryMap (live 33)) 55⟩)

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 145) (cmpR64Imm8Effect (π.pc code 145) 0 0xfe) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (cmpR64Imm8Effect (π.pc code 145) 0 0xfe) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 33, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 143) (testR64R64Effect (π.pc code 143) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (testR64R64Effect (π.pc code 143) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 9)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 142) (callEffect (fun _ => (π.sym "f_4003d0")) (π.pc code 143)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 142) (ForAllInputs (DataPushPre (π.pc code 142))) (callEffect (fun _ => (π.sym "f_4003d0")) (π.pc code 143)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 143⟩) #v[]
    (.terminate (.call ⟨.fn "f_4003d0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 31, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 139) (leaR64Effect (π.pc code 139) 3 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (leaR64Effect (π.pc code 139) 3 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 140) (leaR64Effect (π.pc code 140) 14 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (leaR64Effect (π.pc code 140) 14 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 57), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 138) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 138) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 138) (ForAllInputs (DataRetPre (π.pc code 138))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 133) (addR64Imm8Effect (π.pc code 133) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (addR64Imm8Effect (π.pc code 133) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 134) (popR64Effect (π.pc code 134) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 134) (popR64Effect (π.pc code 134) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 134) (ForAllInputs (DataPopPre (π.pc code 134))) (popR64Effect (π.pc code 134) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 135) (popR64Effect (π.pc code 135) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 135) (popR64Effect (π.pc code 135) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 135) (ForAllInputs (DataPopPre (π.pc code 135))) (popR64Effect (π.pc code 135) 2 14) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 136) (popR64Effect (π.pc code 136) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 136) (popR64Effect (π.pc code 136) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 136) (ForAllInputs (DataPopPre (π.pc code 136))) (popR64Effect (π.pc code 136) 2 15) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 137) (popR64Effect (π.pc code 137) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 137) (popR64Effect (π.pc code 137) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 137) (ForAllInputs (DataPopPre (π.pc code 137))) (popR64Effect (π.pc code 137) 1 5) (Reg.operands [.gpr 4] [])) #v[64]
    (.terminate (.br ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 67), (5, 66), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 60), (15, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 131) (movR64R64Effect (π.pc code 131) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (movR64R64Effect (π.pc code 131) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 132) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 133)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 132) (ForAllInputs (DataPushPre (π.pc code 132))) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 133)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 133⟩) #v[]
    (.terminate (.call ⟨.fn "f_400220", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 27, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 129) (testR64R64Effect (π.pc code 129) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (testR64R64Effect (π.pc code 129) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 128) (callEffect (fun _ => (π.sym "f_4003d0")) (π.pc code 129)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 128) (ForAllInputs (DataPushPre (π.pc code 128))) (callEffect (fun _ => (π.sym "f_4003d0")) (π.pc code 129)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 129⟩) #v[]
    (.terminate (.call ⟨.fn "f_4003d0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 25, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b23_1 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.exec (π.pc code 116) (ForAllInputs (DataStorePre (π.pc code 116) (fun s => AddrMode.addr (.rip (π.rel32 code 63)) s ((π.pc code 116) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 116) (.rip (π.rel32 code 63)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 76) (.exec (π.pc code 117) (ForAllInputs (DataStorePre (π.pc code 117) (fun s => AddrMode.addr (.rip (π.rel32 code 64)) s ((π.pc code 117) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 117) (.rip (π.rel32 code 64)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 77) (.exec (π.pc code 118) (ForAllInputs (DataStorePre (π.pc code 118) (fun s => AddrMode.addr (.rip (π.rel32 code 65)) s ((π.pc code 118) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 118) (.rip (π.rel32 code 65)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 78) (.exec (π.pc code 119) (ForAllInputs (DataStorePre (π.pc code 119) (fun s => AddrMode.addr (.rip (π.rel32 code 66)) s ((π.pc code 119) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 119) (.rip (π.rel32 code 66)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 79) (.exec (π.pc code 120) (ForAllInputs (DataStorePre (π.pc code 120) (fun s => AddrMode.addr (.rip (π.rel32 code 67)) s ((π.pc code 120) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 120) (.rip (π.rel32 code 67)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 80) (.exec (π.pc code 121) (ForAllInputs (DataStorePre (π.pc code 121) (fun s => AddrMode.addr (.rip (π.rel32 code 68)) s ((π.pc code 121) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 121) (.rip (π.rel32 code 68)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 81) (.exec (π.pc code 122) (ForAllInputs (DataStorePre (π.pc code 122) (fun s => AddrMode.addr (.rip (π.rel32 code 69)) s ((π.pc code 122) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 122) (.rip (π.rel32 code 69)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 82) (.exec (π.pc code 123) (ForAllInputs (DataStorePre (π.pc code 123) (fun s => AddrMode.addr (.rip (π.rel32 code 70)) s ((π.pc code 123) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 123) (.rip (π.rel32 code 70)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 83) (.exec (π.pc code 124) (ForAllInputs (DataStorePre (π.pc code 124) (fun s => AddrMode.addr (.rip (π.rel32 code 71)) s ((π.pc code 124) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 124) (.rip (π.rel32 code 71)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 84) (.exec (π.pc code 125) (ForAllInputs (DataStorePre (π.pc code 125) (fun s => AddrMode.addr (.rip (π.rel32 code 72)) s ((π.pc code 125) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 125) (.rip (π.rel32 code 72)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 85) (.exec (π.pc code 126) (ForAllInputs (DataStorePre (π.pc code 126) (fun s => AddrMode.addr (.rip (π.rel32 code 73)) s ((π.pc code 126) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 126) (.rip (π.rel32 code 73)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 86) (.exec (π.pc code 127) (ForAllInputs (DataStorePre (π.pc code 127) (fun s => AddrMode.addr (.rip (π.rel32 code 74)) s ((π.pc code 127) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 127) (.rip (π.rel32 code 74)) 0x0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 87⟩)))))))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 96) (ForAllInputs (DataStorePre (π.pc code 96) (fun s => AddrMode.addr (.rip (π.rel32 code 43)) s ((π.pc code 96) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 96) (.rip (π.rel32 code 43)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.exec (π.pc code 97) (ForAllInputs (DataStorePre (π.pc code 97) (fun s => AddrMode.addr (.rip (π.rel32 code 44)) s ((π.pc code 97) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 97) (.rip (π.rel32 code 44)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 98) (ForAllInputs (DataStorePre (π.pc code 98) (fun s => AddrMode.addr (.rip (π.rel32 code 45)) s ((π.pc code 98) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 98) (.rip (π.rel32 code 45)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.rip (π.rel32 code 46)) s ((π.pc code 99) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 99) (.rip (π.rel32 code 46)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 100) (ForAllInputs (DataStorePre (π.pc code 100) (fun s => AddrMode.addr (.rip (π.rel32 code 47)) s ((π.pc code 100) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 100) (.rip (π.rel32 code 47)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 101) (ForAllInputs (DataStorePre (π.pc code 101) (fun s => AddrMode.addr (.rip (π.rel32 code 48)) s ((π.pc code 101) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 101) (.rip (π.rel32 code 48)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 102) (ForAllInputs (DataStorePre (π.pc code 102) (fun s => AddrMode.addr (.rip (π.rel32 code 49)) s ((π.pc code 102) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 102) (.rip (π.rel32 code 49)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.exec (π.pc code 103) (ForAllInputs (DataStorePre (π.pc code 103) (fun s => AddrMode.addr (.rip (π.rel32 code 50)) s ((π.pc code 103) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 103) (.rip (π.rel32 code 50)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 104) (ForAllInputs (DataStorePre (π.pc code 104) (fun s => AddrMode.addr (.rip (π.rel32 code 51)) s ((π.pc code 104) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 104) (.rip (π.rel32 code 51)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.exec (π.pc code 105) (ForAllInputs (DataStorePre (π.pc code 105) (fun s => AddrMode.addr (.rip (π.rel32 code 52)) s ((π.pc code 105) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 105) (.rip (π.rel32 code 52)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.exec (π.pc code 106) (ForAllInputs (DataStorePre (π.pc code 106) (fun s => AddrMode.addr (.rip (π.rel32 code 53)) s ((π.pc code 106) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 106) (.rip (π.rel32 code 53)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 107) (ForAllInputs (DataStorePre (π.pc code 107) (fun s => AddrMode.addr (.rip (π.rel32 code 54)) s ((π.pc code 107) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 107) (.rip (π.rel32 code 54)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.exec (π.pc code 108) (ForAllInputs (DataStorePre (π.pc code 108) (fun s => AddrMode.addr (.rip (π.rel32 code 55)) s ((π.pc code 108) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 108) (.rip (π.rel32 code 55)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.exec (π.pc code 109) (ForAllInputs (DataStorePre (π.pc code 109) (fun s => AddrMode.addr (.rip (π.rel32 code 56)) s ((π.pc code 109) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 109) (.rip (π.rel32 code 56)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 110) (ForAllInputs (DataStorePre (π.pc code 110) (fun s => AddrMode.addr (.rip (π.rel32 code 57)) s ((π.pc code 110) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 110) (.rip (π.rel32 code 57)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 70) (.exec (π.pc code 111) (ForAllInputs (DataStorePre (π.pc code 111) (fun s => AddrMode.addr (.rip (π.rel32 code 58)) s ((π.pc code 111) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 111) (.rip (π.rel32 code 58)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.exec (π.pc code 112) (ForAllInputs (DataStorePre (π.pc code 112) (fun s => AddrMode.addr (.rip (π.rel32 code 59)) s ((π.pc code 112) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 112) (.rip (π.rel32 code 59)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 113) (ForAllInputs (DataStorePre (π.pc code 113) (fun s => AddrMode.addr (.rip (π.rel32 code 60)) s ((π.pc code 113) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 113) (.rip (π.rel32 code 60)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 73) (.exec (π.pc code 114) (ForAllInputs (DataStorePre (π.pc code 114) (fun s => AddrMode.addr (.rip (π.rel32 code 61)) s ((π.pc code 114) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 114) (.rip (π.rel32 code 61)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 74) (.exec (π.pc code 115) (ForAllInputs (DataStorePre (π.pc code 115) (fun s => AddrMode.addr (.rip (π.rel32 code 62)) s ((π.pc code 115) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 115) (.rip (π.rel32 code 62)) 0x0) (Reg.operands [] [])) #v[]
    (b23_1 π))))))))))))))))))))

@[cfg_block] noncomputable def b22_1 (π : Placement) : Body LinuxUser.KernelData 75 :=
  .letOp (n := 75) (.exec (π.pc code 84) (ForAllInputs (DataStorePre (π.pc code 84) (fun s => AddrMode.addr (.rip (π.rel32 code 31)) s ((π.pc code 84) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 84) (.rip (π.rel32 code 31)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 76) (.exec (π.pc code 85) (ForAllInputs (DataStorePre (π.pc code 85) (fun s => AddrMode.addr (.rip (π.rel32 code 32)) s ((π.pc code 85) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 85) (.rip (π.rel32 code 32)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 77) (.exec (π.pc code 86) (ForAllInputs (DataStorePre (π.pc code 86) (fun s => AddrMode.addr (.rip (π.rel32 code 33)) s ((π.pc code 86) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 86) (.rip (π.rel32 code 33)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 78) (.exec (π.pc code 87) (ForAllInputs (DataStorePre (π.pc code 87) (fun s => AddrMode.addr (.rip (π.rel32 code 34)) s ((π.pc code 87) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 87) (.rip (π.rel32 code 34)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 79) (.exec (π.pc code 88) (ForAllInputs (DataStorePre (π.pc code 88) (fun s => AddrMode.addr (.rip (π.rel32 code 35)) s ((π.pc code 88) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 88) (.rip (π.rel32 code 35)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 80) (.exec (π.pc code 89) (ForAllInputs (DataStorePre (π.pc code 89) (fun s => AddrMode.addr (.rip (π.rel32 code 36)) s ((π.pc code 89) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 89) (.rip (π.rel32 code 36)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 81) (.exec (π.pc code 90) (ForAllInputs (DataStorePre (π.pc code 90) (fun s => AddrMode.addr (.rip (π.rel32 code 37)) s ((π.pc code 90) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 90) (.rip (π.rel32 code 37)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 82) (.exec (π.pc code 91) (ForAllInputs (DataStorePre (π.pc code 91) (fun s => AddrMode.addr (.rip (π.rel32 code 38)) s ((π.pc code 91) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 91) (.rip (π.rel32 code 38)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 83) (.exec (π.pc code 92) (ForAllInputs (DataStorePre (π.pc code 92) (fun s => AddrMode.addr (.rip (π.rel32 code 39)) s ((π.pc code 92) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 92) (.rip (π.rel32 code 39)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 84) (.exec (π.pc code 93) (ForAllInputs (DataStorePre (π.pc code 93) (fun s => AddrMode.addr (.rip (π.rel32 code 40)) s ((π.pc code 93) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 93) (.rip (π.rel32 code 40)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 85) (.exec (π.pc code 94) (ForAllInputs (DataStorePre (π.pc code 94) (fun s => AddrMode.addr (.rip (π.rel32 code 41)) s ((π.pc code 94) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 94) (.rip (π.rel32 code 41)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 86) (.exec (π.pc code 95) (ForAllInputs (DataStorePre (π.pc code 95) (fun s => AddrMode.addr (.rip (π.rel32 code 42)) s ((π.pc code 95) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 95) (.rip (π.rel32 code 42)) 0x0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 87⟩)))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 64) (ForAllInputs (DataStorePre (π.pc code 64) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 64) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 64) (.rip (π.rel32 code 11)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.exec (π.pc code 65) (ForAllInputs (DataStorePre (π.pc code 65) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 65) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 65) (.rip (π.rel32 code 12)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 66) (ForAllInputs (DataStorePre (π.pc code 66) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 66) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 66) (.rip (π.rel32 code 13)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 67) (ForAllInputs (DataStorePre (π.pc code 67) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 67) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 67) (.rip (π.rel32 code 14)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 68) (ForAllInputs (DataStorePre (π.pc code 68) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 68) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 68) (.rip (π.rel32 code 15)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 69) (ForAllInputs (DataStorePre (π.pc code 69) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 69) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 69) (.rip (π.rel32 code 16)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 70) (ForAllInputs (DataStorePre (π.pc code 70) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 70) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 70) (.rip (π.rel32 code 17)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.rip (π.rel32 code 18)) s ((π.pc code 71) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 71) (.rip (π.rel32 code 18)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 72) (ForAllInputs (DataStorePre (π.pc code 72) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 72) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 72) (.rip (π.rel32 code 19)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.exec (π.pc code 73) (ForAllInputs (DataStorePre (π.pc code 73) (fun s => AddrMode.addr (.rip (π.rel32 code 20)) s ((π.pc code 73) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 73) (.rip (π.rel32 code 20)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.exec (π.pc code 74) (ForAllInputs (DataStorePre (π.pc code 74) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 74) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 74) (.rip (π.rel32 code 21)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 75) (ForAllInputs (DataStorePre (π.pc code 75) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 75) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 75) (.rip (π.rel32 code 22)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.exec (π.pc code 76) (ForAllInputs (DataStorePre (π.pc code 76) (fun s => AddrMode.addr (.rip (π.rel32 code 23)) s ((π.pc code 76) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 76) (.rip (π.rel32 code 23)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.exec (π.pc code 77) (ForAllInputs (DataStorePre (π.pc code 77) (fun s => AddrMode.addr (.rip (π.rel32 code 24)) s ((π.pc code 77) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 77) (.rip (π.rel32 code 24)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 78) (ForAllInputs (DataStorePre (π.pc code 78) (fun s => AddrMode.addr (.rip (π.rel32 code 25)) s ((π.pc code 78) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 78) (.rip (π.rel32 code 25)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 70) (.exec (π.pc code 79) (ForAllInputs (DataStorePre (π.pc code 79) (fun s => AddrMode.addr (.rip (π.rel32 code 26)) s ((π.pc code 79) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 79) (.rip (π.rel32 code 26)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.exec (π.pc code 80) (ForAllInputs (DataStorePre (π.pc code 80) (fun s => AddrMode.addr (.rip (π.rel32 code 27)) s ((π.pc code 80) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 80) (.rip (π.rel32 code 27)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 72) (.exec (π.pc code 81) (ForAllInputs (DataStorePre (π.pc code 81) (fun s => AddrMode.addr (.rip (π.rel32 code 28)) s ((π.pc code 81) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 81) (.rip (π.rel32 code 28)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 73) (.exec (π.pc code 82) (ForAllInputs (DataStorePre (π.pc code 82) (fun s => AddrMode.addr (.rip (π.rel32 code 29)) s ((π.pc code 82) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 82) (.rip (π.rel32 code 29)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 74) (.exec (π.pc code 83) (ForAllInputs (DataStorePre (π.pc code 83) (fun s => AddrMode.addr (.rip (π.rel32 code 30)) s ((π.pc code 83) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 83) (.rip (π.rel32 code 30)) 0x0) (Reg.operands [] [])) #v[]
    (b22_1 π))))))))))))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (cmpM8Imm8Effect (π.pc code 62) 7 (.rip (π.rel32 code 10)) 0x1) (EffectPart.reads (.flag .ZF) [] []) (.flag .ZF)) #v[]
    (.letOp (n := 56) (.exec (π.pc code 62) (ForAllInputs (DataLoadPre (π.pc code 62) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 62) + BitVec.ofNat 64 7)) 1)) (cmpM8Imm8Effect (π.pc code 62) 7 (.rip (π.rel32 code 10)) 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 62)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 61) (ForAllInputs (DataPushPre (π.pc code 61))) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 62)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 62⟩) #v[]
    (.terminate (.call ⟨.fn "f_400220", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 21, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (movsxdR64M32Effect (π.pc code 57) 7 7 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 57) (ForAllInputs (DataLoadPre (π.pc code 57) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 57) + BitVec.ofNat 64 7)) 4)) (movsxdR64M32Effect (π.pc code 57) 7 7 (.rip (π.rel32 code 7))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 58) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 58) 10 (.rip (π.rel32 code 8)) 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 59) (testR64R64Effect (π.pc code 59) 7 7) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 7] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 59) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (testR64R64Effect (π.pc code 59) 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[55, 55]
    (.letOp (n := 60) (.pure (condOp 8)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (20, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (20, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (leaR64Effect (π.pc code 53) 0 (.base 14 (.d32 0x451080))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (leaR64Effect (π.pc code 53) 0 (.base 14 (.d32 0x451080))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 54) (addR64Imm8Effect (π.pc code 54) 14 0x4) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (addR64Imm8Effect (π.pc code 54) 14 0x4) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 55) (xorR32R32Effect (π.pc code 55) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (xorR32R32Effect (π.pc code 55) 3 15 15) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 57), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b17 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 19, RegMap.args (entryMap (live 17)) 55⟩)

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (xorR32R32Effect (π.pc code 49) 3 15 15) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (xorR32R32Effect (π.pc code 49) 3 15 15) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 50) (cmpR64Imm8Effect (π.pc code 50) 3 0x18) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (cmpR64Imm8Effect (π.pc code 50) 3 0x18) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (cmpR64Imm8Effect (π.pc code 47) 14 0x10) (EffectPart.reads (.flag .ZF) [.gpr 14] []) (.flag .ZF)) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (cmpR64Imm8Effect (π.pc code 47) 14 0x10) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movR64R64Effect (π.pc code 45) 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR64R64Effect (π.pc code 45) 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 45)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 44) (ForAllInputs (DataPushPre (π.pc code 44))) (callEffect (fun _ => (π.sym "f_400220")) (π.pc code 45)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 45⟩) #v[]
    (.terminate (.call ⟨.fn "f_400220", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movsxdR64M32Effect (π.pc code 39) 3 7 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 39) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (π.pc code 39) 3 7 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 40) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 40) 6 (.base 0 .none) 0xffffffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 41) (movR64R64Effect (π.pc code 41) 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64R64Effect (π.pc code 41) 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 60) (.out (π.pc code 42) (testR64R64Effect (π.pc code 42) 7 7) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 7] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 61) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (testR64R64Effect (π.pc code 42) 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[55, 55]
    (.letOp (n := 62) (.pure (condOp 8)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 6, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (20, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 13, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (20, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (leaR64Effect (π.pc code 36) 0 (.base 3 (.d32 0x451080))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (leaR64Effect (π.pc code 36) 0 (.base 3 (.d32 0x451080))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 37) (addR64Imm8Effect (π.pc code 37) 3 0x4) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (addR64Imm8Effect (π.pc code 37) 3 0x4) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 38) (xorR32R32Effect (π.pc code 38) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (xorR32R32Effect (π.pc code 38) 2 5 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 4), (5, 59), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 15 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 34) (cmpR64Imm8Effect (π.pc code 34) 3 0x18) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (cmpR64Imm8Effect (π.pc code 34) 3 0x18) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 55), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (leaR64Effect (π.pc code 31) 15 (.base 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (leaR64Effect (π.pc code 31) 15 (.base 0 (.d8 0x4))) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (cmpRaxImm32Effect (π.pc code 29) 0x451088) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cmpRaxImm32Effect (π.pc code 29) 0x451088) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (movR8Imm8Effect (π.pc code 26) 3 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (movR8Imm8Effect (π.pc code 26) 3 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 27) (testR64R64Effect (π.pc code 27) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (testR64R64Effect (π.pc code 27) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (testR8Imm8Effect (π.pc code 24) 5 0x1) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (testR8Imm8Effect (π.pc code 24) 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR32Imm32Effect (π.pc code 19) 5 3 0x10) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32Imm32Effect (π.pc code 19) 5 3 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 20) (movR32Imm32Effect (π.pc code 20) 6 14 0x8) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32Imm32Effect (π.pc code 20) 6 14 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 21) (movR8Imm8Effect (π.pc code 21) 3 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR8Imm8Effect (π.pc code 21) 3 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 22) (movR64Imm32Effect (π.pc code 22) 0 0x451080) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64Imm32Effect (π.pc code 22) 0 0x451080) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (fun _ => nopEffect (π.pc code 23) 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 55), (4, 4), (5, 59), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 14) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 14) (.rip (π.rel32 code 4)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 15) + BitVec.ofNat 64 8)) 4)) (movM32Imm32Effect (π.pc code 15) 8 (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 16) (leaR64Effect (π.pc code 16) 6 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (leaR64Effect (π.pc code 16) 6 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 17) (movR64R64Effect (π.pc code 17) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 18) (callEffect (fun _ => (π.sym "f_400260")) (π.pc code 19)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 18) (ForAllInputs (DataPushPre (π.pc code 18))) (callEffect (fun _ => (π.sym "f_400260")) (π.pc code 19)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 19⟩) #v[]
    (.terminate (.call ⟨.fn "f_400260", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 13) (callEffect (fun _ => (π.sym "f_400280")) (π.pc code 14)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 13) (ForAllInputs (DataPushPre (π.pc code 13))) (callEffect (fun _ => (π.sym "f_400280")) (π.pc code 14)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 14⟩) #v[]
    (.terminate (.call ⟨.fn "f_400280", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR64M64Effect (π.pc code 9) 3 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 9) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 9) 3 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 10) (testR64R64Effect (π.pc code 10) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR64R64Effect (π.pc code 10) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[55, 15]
    (.letOp (n := 58) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 59) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[57, 14]
    (.letOp (n := 60) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[57, 14]
    (.letOp (n := 61) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[59, 3]
    (.letOp (n := 62) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 63) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x28) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 7) (cmpM8Imm8Effect (π.pc code 7) 7 (.rip (π.rel32 code 1)) 0x1) (EffectPart.reads (.flag .ZF) [] []) (.flag .ZF)) #v[]
    (.letOp (n := 66) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 7) + BitVec.ofNat 64 7)) 1)) (cmpM8Imm8Effect (π.pc code 7) 7 (.rip (π.rel32 code 1)) 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (cmpM8Imm8Effect (π.pc code 0) 7 (.rip (π.rel32 code 0)) 0x0) (EffectPart.reads (.flag .ZF) [] []) (.flag .ZF)) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 0) + BitVec.ofNat 64 7)) 1)) (cmpM8Imm8Effect (π.pc code 0) 7 (.rip (π.rel32 code 0)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) (.node
    (b35 π) .nil .nil) .nil) (.node (b27 π) .nil .nil))) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π) .nil .nil)) (.node (b13 π) (.node
    (b21 π) (.node (b37 π) .nil .nil) .nil) (.node (b29 π) .nil .nil)))) (.node (b2 π) (.node
    (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) .nil .nil) .nil) (.node (b24 π) .nil .nil))
    (.node (b12 π) (.node (b20 π) (.node (b36 π) .nil .nil) .nil) (.node (b28 π) .nil .nil)))
    (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node (b34 π) .nil .nil) .nil) (.node
    (b26 π) .nil .nil)) (.node (b14 π) (.node (b22 π) (.node (b38 π) .nil .nil) .nil) (.node
    (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_4005f0", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4005f0 : Nat := 0
noncomputable abbrev block_0x4005fd : Nat := 1
noncomputable abbrev block_0x400614 : Nat := 2
noncomputable abbrev block_0x400620 : Nat := 3
noncomputable abbrev block_0x400628 : Nat := 4
noncomputable abbrev block_0x400648 : Nat := 5
noncomputable abbrev block_0x400660 : Nat := 6
noncomputable abbrev block_0x400666 : Nat := 7
noncomputable abbrev block_0x40066e : Nat := 8
noncomputable abbrev block_0x400676 : Nat := 9
noncomputable abbrev block_0x400680 : Nat := 10
noncomputable abbrev block_0x400689 : Nat := 11
noncomputable abbrev block_0x400696 : Nat := 12
noncomputable abbrev block_0x4006a7 : Nat := 13
noncomputable abbrev block_0x4006ac : Nat := 14
noncomputable abbrev block_0x4006c0 : Nat := 15
noncomputable abbrev block_0x4006c6 : Nat := 16
noncomputable abbrev block_0x4006cf : Nat := 17
noncomputable abbrev block_0x4006d1 : Nat := 18
noncomputable abbrev block_0x4006e1 : Nat := 19
noncomputable abbrev block_0x4006f7 : Nat := 20
noncomputable abbrev block_0x4006fc : Nat := 21
noncomputable abbrev block_0x400709 : Nat := 22
noncomputable abbrev block_0x4007e9 : Nat := 23
noncomputable abbrev block_0x4008c9 : Nat := 24
noncomputable abbrev block_0x4008ce : Nat := 25
noncomputable abbrev block_0x4008d3 : Nat := 26
noncomputable abbrev block_0x4008db : Nat := 27
noncomputable abbrev block_0x4008e5 : Nat := 28
noncomputable abbrev block_0x4008e6 : Nat := 29
noncomputable abbrev block_0x400900 : Nat := 30
noncomputable abbrev block_0x400905 : Nat := 31
noncomputable abbrev block_0x40090a : Nat := 32
noncomputable abbrev block_0x400910 : Nat := 33
noncomputable abbrev block_0x400920 : Nat := 34
noncomputable abbrev block_0x400925 : Nat := 35
noncomputable abbrev block_0x400937 : Nat := 36
noncomputable abbrev block_0x400956 : Nat := 37
noncomputable abbrev block_0x40095c : Nat := 38

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 39 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 39 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_4005f0
