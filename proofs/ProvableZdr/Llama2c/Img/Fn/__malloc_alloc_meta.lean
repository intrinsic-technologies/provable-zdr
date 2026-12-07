/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Neg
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

namespace ProvableZdr.Llama2c.Img.Fn.__malloc_alloc_meta

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x55, 0x53, 0x48, 0x83, 0xEC, 0x10, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0,
    0x74, 0x4A, 0x48, 0x8B, 0x1D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xDB, 0x0F, 0x84, 0xAB, 0x00,
    0x00, 0x00, 0x48, 0x8B, 0x43, 0x08, 0x48, 0x39, 0xC3, 0x0F, 0x84, 0xD1, 0x02, 0x00, 0x00, 0x48,
    0x8B, 0x13, 0x48, 0x89, 0x42, 0x08, 0x48, 0x8B, 0x13, 0x48, 0x89, 0x10, 0x48, 0x3B, 0x1D, 0x00,
    0x00, 0x00, 0x00, 0x0F, 0x84, 0xA7, 0x02, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC0, 0x0F, 0x11, 0x03,
    0x48, 0x83, 0xC4, 0x10, 0x48, 0x89, 0xD8, 0x5B, 0x5D, 0x41, 0x5C, 0xC3, 0x48, 0x8D, 0x6C, 0x24,
    0x08, 0x48, 0x8B, 0x15, 0x00, 0x00, 0x00, 0x00, 0x31, 0xDB, 0x48, 0x69, 0xC5, 0x6D, 0x4E, 0xC6,
    0x41, 0x48, 0x89, 0x44, 0x24, 0x08, 0xEB, 0x0C, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xC3, 0x10, 0x48, 0x8B, 0x04, 0x1A, 0x48, 0x85, 0xC0, 0x74, 0x25, 0x48, 0x83, 0xF8,
    0x19, 0x75, 0xED, 0x48, 0x8B, 0x74, 0x1A, 0x08, 0x48, 0x89, 0xEF, 0xBA, 0x08, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xC6, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x15, 0x00, 0x00, 0x00, 0x00,
    0xEB, 0xCE, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24,
    0x08, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x45, 0xFF, 0xFF, 0xFF, 0x48, 0x8B, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x74, 0x29, 0x48, 0x8B, 0x1D, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xE8, 0x01, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC0, 0x48,
    0x8D, 0x43, 0x28, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x11, 0x03, 0xE9, 0x4E, 0xFF,
    0xFF, 0xFF, 0x4C, 0x8B, 0x25, 0x00, 0x00, 0x00, 0x00, 0x4D, 0x85, 0xE4, 0x74, 0x41, 0x48, 0x8B,
    0x2D, 0x00, 0x00, 0x00, 0x00, 0x49, 0x83, 0xEC, 0x01, 0xF7, 0xC5, 0xFF, 0x0F, 0x00, 0x00, 0x0F,
    0x85, 0xDF, 0x00, 0x00, 0x00, 0xBA, 0x03, 0x00, 0x00, 0x00, 0xBE, 0x00, 0x10, 0x00, 0x00, 0x48,
    0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x0F, 0x85, 0x92, 0x01, 0x00, 0x00, 0x48,
    0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x60, 0xFF, 0xE9, 0xB5, 0x00, 0x00, 0x00, 0x48,
    0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0xFF, 0x74, 0x3E, 0x48, 0x85, 0xC0, 0x0F,
    0x84, 0xFD, 0x00, 0x00, 0x00, 0x48, 0x8D, 0xB8, 0x00, 0x10, 0x00, 0x00, 0xB8, 0x0C, 0x00, 0x00,
    0x00, 0x0F, 0x05, 0x48, 0x89, 0xC5, 0x48, 0x39, 0xC7, 0x0F, 0x84, 0x3F, 0x01, 0x00, 0x00, 0x4C,
    0x8B, 0x25, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xFF,
    0xFF, 0x4D, 0x85, 0xE4, 0x0F, 0x85, 0x74, 0xFF, 0xFF, 0xFF, 0x48, 0x8B, 0x0D, 0x00, 0x00, 0x00,
    0x00, 0x45, 0x31, 0xC9, 0x31, 0xD2, 0x31, 0xFF, 0x41, 0xBC, 0x02, 0x00, 0x00, 0x00, 0x41, 0xB8,
    0xFF, 0xFF, 0xFF, 0xFF, 0x49, 0xD3, 0xE4, 0xB9, 0x22, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xE6, 0x48,
    0xC1, 0xE6, 0x0C, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xF8, 0xFF, 0x0F, 0x84, 0x7E, 0xFE,
    0xFF, 0xFF, 0x48, 0x8D, 0xA8, 0x00, 0x10, 0x00, 0x00, 0x49, 0x8D, 0x44, 0x24, 0xFF, 0x48, 0x83,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x01, 0x48, 0x89, 0x2D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x05,
    0x00, 0x00, 0x00, 0x00, 0xF7, 0xC5, 0xFF, 0x0F, 0x00, 0x00, 0x0F, 0x84, 0x25, 0xFF, 0xFF, 0xFF,
    0x49, 0x83, 0xEC, 0x02, 0x48, 0x8D, 0x85, 0x00, 0x10, 0x00, 0x00, 0x4C, 0x89, 0x25, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x85, 0xC0, 0x0F, 0x84, 0xBB, 0x00, 0x00, 0x00, 0x48, 0x89, 0x68, 0x08, 0x48, 0x8B, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x2D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x45, 0x00, 0x48,
    0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x40, 0x10, 0x65, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x05,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x58, 0x18, 0xB8, 0x64, 0x00, 0x00, 0x00, 0xE9, 0x82, 0xFE,
    0xFF, 0xFF, 0xBA, 0x0C, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xE7, 0x48, 0x89, 0xD0, 0x0F, 0x05, 0x48,
    0x89, 0xC5, 0x48, 0xF7, 0xDD, 0x81, 0xE5, 0xFF, 0x0F, 0x00, 0x00, 0x48, 0x01, 0xC5, 0x48, 0x89,
    0xD0, 0x48, 0x89, 0x2D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x81, 0xC5, 0x00, 0x20, 0x00, 0x00, 0x48,
    0x89, 0xEF, 0x0F, 0x05, 0x48, 0x39, 0xC5, 0x0F, 0x85, 0xE2, 0xFE, 0xFF, 0xFF, 0x45, 0x31, 0xC9,
    0x41, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0xB9, 0x32, 0x00, 0x00, 0x00, 0x31, 0xD2, 0x48, 0x8B, 0x3D,
    0x00, 0x00, 0x00, 0x00, 0xBE, 0x00, 0x10, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89,
    0x2D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x81, 0xED, 0x00, 0x10, 0x00, 0x00, 0xE9, 0x33, 0xFF, 0xFF,
    0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x83, 0x38, 0x26, 0x0F, 0x84, 0x60, 0xFE, 0xFF, 0xFF, 0xE9,
    0x6C, 0xFD, 0xFF, 0xFF, 0x48, 0x89, 0x2D, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x3D, 0xFF, 0xFF, 0xFF,
    0x48, 0x8B, 0x43, 0x08, 0x48, 0x89, 0x05, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x49, 0xFD, 0xFF, 0xFF,
    0x48, 0xC7, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x39, 0xFD, 0xFF, 0xFF]
  instrs := [(0x0, 2), (0x2, 1), (0x3, 1), (0x4, 4), (0x8, 6), (0xe, 2), (0x10, 2), (0x12, 7),
    (0x19, 3), (0x1c, 6), (0x22, 4), (0x26, 3), (0x29, 6), (0x2f, 3), (0x32, 4), (0x36, 3),
    (0x39, 3), (0x3c, 7), (0x43, 6), (0x49, 4), (0x4d, 3), (0x50, 4), (0x54, 3), (0x57, 1),
    (0x58, 1), (0x59, 2), (0x5b, 1), (0x5c, 5), (0x61, 7), (0x68, 2), (0x6a, 7), (0x71, 5),
    (0x76, 2), (0x80, 4), (0x84, 4), (0x88, 3), (0x8b, 2), (0x8d, 4), (0x91, 2), (0x93, 5),
    (0x98, 3), (0x9b, 5), (0xa0, 4), (0xa4, 5), (0xa9, 7), (0xb0, 2), (0xb2, 10), (0xbc, 5),
    (0xc1, 7), (0xc8, 5), (0xcd, 7), (0xd4, 3), (0xd7, 2), (0xd9, 7), (0xe0, 4), (0xe4, 7),
    (0xeb, 4), (0xef, 4), (0xf3, 7), (0xfa, 3), (0xfd, 5), (0x102, 7), (0x109, 3), (0x10c, 2),
    (0x10e, 7), (0x115, 4), (0x119, 6), (0x11f, 6), (0x125, 5), (0x12a, 5), (0x12f, 3), (0x132, 5),
    (0x137, 2), (0x139, 6), (0x13f, 7), (0x146, 4), (0x14a, 5), (0x14f, 7), (0x156, 4), (0x15a, 2),
    (0x15c, 3), (0x15f, 6), (0x165, 7), (0x16c, 5), (0x171, 2), (0x173, 3), (0x176, 3), (0x179, 6),
    (0x17f, 7), (0x186, 11), (0x191, 3), (0x194, 6), (0x19a, 7), (0x1a1, 3), (0x1a4, 2), (0x1a6, 2),
    (0x1a8, 6), (0x1ae, 6), (0x1b4, 3), (0x1b7, 5), (0x1bc, 3), (0x1bf, 4), (0x1c3, 5), (0x1c8, 4),
    (0x1cc, 6), (0x1d2, 7), (0x1d9, 5), (0x1de, 8), (0x1e6, 7), (0x1ed, 7), (0x1f4, 6), (0x1fa, 6),
    (0x200, 4), (0x204, 7), (0x20b, 7), (0x212, 7), (0x219, 7), (0x220, 3), (0x223, 6), (0x229, 4),
    (0x22d, 7), (0x234, 7), (0x23b, 4), (0x23f, 7), (0x246, 7), (0x24d, 7), (0x254, 4), (0x258, 5),
    (0x25d, 5), (0x262, 5), (0x267, 3), (0x26a, 3), (0x26d, 2), (0x26f, 3), (0x272, 3), (0x275, 6),
    (0x27b, 3), (0x27e, 3), (0x281, 7), (0x288, 7), (0x28f, 3), (0x292, 2), (0x294, 3), (0x297, 6),
    (0x29d, 3), (0x2a0, 6), (0x2a6, 5), (0x2ab, 2), (0x2ad, 7), (0x2b4, 5), (0x2b9, 5), (0x2be, 7),
    (0x2c5, 7), (0x2cc, 5), (0x2d1, 5), (0x2d6, 3), (0x2d9, 6), (0x2df, 5), (0x2e4, 7), (0x2eb, 5),
    (0x2f0, 4), (0x2f4, 7), (0x2fb, 5), (0x300, 11), (0x30b, 5)]
  relocs := [⟨0xa, .pc32, "__malloc_context", 4⟩, ⟨0x15, .pc32, "__malloc_context", 12⟩,
    ⟨0x3f, .pc32, "__malloc_context", 12⟩, ⟨0x64, .pc32, "__libc", 4⟩,
    ⟨0xa5, .plt32, "memcpy", (-4)⟩, ⟨0xac, .pc32, "__libc", 4⟩,
    ⟨0xb4, .pc32, "__malloc_context", 0⟩, ⟨0xc4, .pc32, "__malloc_context", (-4)⟩,
    ⟨0xd0, .pc32, "__malloc_context", 28⟩, ⟨0xdc, .pc32, "__malloc_context", 20⟩,
    ⟨0xe7, .pc32, "__malloc_context", 28⟩, ⟨0xf6, .pc32, "__malloc_context", 20⟩,
    ⟨0x105, .pc32, "__malloc_context", 36⟩, ⟨0x111, .pc32, "__malloc_context", 68⟩,
    ⟨0x133, .plt32, "__mprotect", (-4)⟩, ⟨0x142, .pc32, "__malloc_context", 36⟩,
    ⟨0x152, .pc32, "__malloc_context", 916⟩, ⟨0x182, .pc32, "__malloc_context", 36⟩,
    ⟨0x189, .pc32, "__malloc_context", 912⟩, ⟨0x19d, .pc32, "__malloc_context", 44⟩,
    ⟨0x1c4, .plt32, "__mmap", (-4)⟩, ⟨0x1e1, .pc32, "__malloc_context", 43⟩,
    ⟨0x1e9, .pc32, "__malloc_context", 68⟩, ⟨0x1f0, .pc32, "__malloc_context", 36⟩,
    ⟨0x20e, .pc32, "__malloc_context", 36⟩, ⟨0x215, .pc32, "__malloc_context", 68⟩,
    ⟨0x21c, .pc32, "__malloc_context", 60⟩, ⟨0x230, .pc32, "__malloc_context", (-4)⟩,
    ⟨0x237, .pc32, "__malloc_context", 60⟩, ⟨0x242, .pc32, "__malloc_context", 60⟩,
    ⟨0x250, .pc32, "__malloc_context", 60⟩, ⟨0x284, .pc32, "__malloc_context", 916⟩,
    ⟨0x2b0, .pc32, "__malloc_context", 916⟩, ⟨0x2ba, .plt32, "__mmap", (-4)⟩,
    ⟨0x2c1, .pc32, "__malloc_context", 916⟩, ⟨0x2d2, .plt32, "__errno_location", (-4)⟩,
    ⟨0x2e7, .pc32, "__malloc_context", 52⟩, ⟨0x2f7, .pc32, "__malloc_context", 12⟩,
    ⟨0x303, .pc32, "__malloc_context", 8⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x4 (.node 0x12 (.node 0x36 (.node 0x71 (.node 0x10c
    (.node 0x258 .nil .nil) .nil) (.node 0x1a6 (.node 0x2eb .nil .nil) .nil)) (.node 0xbc
    (.node 0x15a (.node 0x297 .nil .nil) .nil) (.node 0x1fa .nil .nil))) (.node 0x57 (.node 0x93
    (.node 0x132 (.node 0x275 .nil .nil) .nil) (.node 0x1c8 .nil .nil)) (.node 0xe4 (.node 0x179
    (.node 0x2be .nil .nil) .nil) (.node 0x229 .nil .nil)))) (.node 0x26 (.node 0x49 (.node 0x88
    (.node 0x11f (.node 0x26a .nil .nil) .nil) (.node 0x1b7 (.node 0x300 .nil .nil) .nil))
    (.node 0xd4 (.node 0x16c (.node 0x2ab .nil .nil) .nil) (.node 0x212 .nil .nil))) (.node 0x5c
    (.node 0xa4 (.node 0x146 (.node 0x288 .nil .nil) .nil) (.node 0x1de .nil .nil)) (.node 0xfa
    (.node 0x194 (.node 0x2d6 .nil .nil) .nil) (.node 0x23f .nil .nil))))) (.node 0xe (.node 0x1c
    (.node 0x3c (.node 0x80 (.node 0x115 (.node 0x262 .nil .nil) .nil) (.node 0x1ae
    (.node 0x2f4 .nil .nil) .nil)) (.node 0xc8 (.node 0x15f (.node 0x2a0 .nil .nil) .nil)
    (.node 0x204 .nil .nil))) (.node 0x59 (.node 0x9b (.node 0x139 (.node 0x27e .nil .nil) .nil)
    (.node 0x1d2 .nil .nil)) (.node 0xef (.node 0x186 (.node 0x2cc .nil .nil) .nil)
    (.node 0x234 .nil .nil)))) (.node 0x2f (.node 0x50 (.node 0x8d (.node 0x12a
    (.node 0x26f .nil .nil) .nil) (.node 0x1bf .nil .nil)) (.node 0xd9 (.node 0x173
    (.node 0x2b4 .nil .nil) .nil) (.node 0x220 .nil .nil))) (.node 0x68 (.node 0xb0 (.node 0x14f
    (.node 0x292 .nil .nil) .nil) (.node 0x1ed .nil .nil)) (.node 0x102 (.node 0x1a1
    (.node 0x2df .nil .nil) .nil) (.node 0x24d .nil .nil)))))) (.node 0x3 (.node 0x8 (.node 0x19
    (.node 0x39 (.node 0x76 (.node 0x10e (.node 0x25d .nil .nil) .nil) (.node 0x1a8
    (.node 0x2f0 .nil .nil) .nil)) (.node 0xc1 (.node 0x15c (.node 0x29d .nil .nil) .nil)
    (.node 0x200 .nil .nil))) (.node 0x58 (.node 0x98 (.node 0x137 (.node 0x27b .nil .nil) .nil)
    (.node 0x1cc .nil .nil)) (.node 0xeb (.node 0x17f (.node 0x2c5 .nil .nil) .nil)
    (.node 0x22d .nil .nil)))) (.node 0x29 (.node 0x4d (.node 0x8b (.node 0x125
    (.node 0x26d .nil .nil) .nil) (.node 0x1bc (.node 0x30b .nil .nil) .nil)) (.node 0xd7
    (.node 0x171 (.node 0x2ad .nil .nil) .nil) (.node 0x219 .nil .nil))) (.node 0x61 (.node 0xa9
    (.node 0x14a (.node 0x28f .nil .nil) .nil) (.node 0x1e6 .nil .nil)) (.node 0xfd (.node 0x19a
    (.node 0x2d9 .nil .nil) .nil) (.node 0x246 .nil .nil))))) (.node 0x10 (.node 0x22 (.node 0x43
    (.node 0x84 (.node 0x119 (.node 0x267 .nil .nil) .nil) (.node 0x1b4
    (.node 0x2fb .nil .nil) .nil)) (.node 0xcd (.node 0x165 (.node 0x2a6 .nil .nil) .nil)
    (.node 0x20b .nil .nil))) (.node 0x5b (.node 0xa0 (.node 0x13f (.node 0x281 .nil .nil) .nil)
    (.node 0x1d9 .nil .nil)) (.node 0xf3 (.node 0x191 (.node 0x2d1 .nil .nil) .nil)
    (.node 0x23b .nil .nil)))) (.node 0x32 (.node 0x54 (.node 0x91 (.node 0x12f
    (.node 0x272 .nil .nil) .nil) (.node 0x1c3 .nil .nil)) (.node 0xe0 (.node 0x176
    (.node 0x2b9 .nil .nil) .nil) (.node 0x223 .nil .nil))) (.node 0x6a (.node 0xb2 (.node 0x156
    (.node 0x294 .nil .nil) .nil) (.node 0x1f4 .nil .nil)) (.node 0x109 (.node 0x1a4
    (.node 0x2e4 .nil .nil) .nil) (.node 0x254 .nil .nil)))))))
  firsts := (.node 0x0 (.node 0x7 (.node 0xd (.node 0x21 (.node 0x37 (.node 0x71 .nil .nil) .nil)
    (.node 0x52 (.node 0x90 .nil .nil) .nil)) (.node 0x2c (.node 0x48 (.node 0x84 .nil .nil) .nil)
    (.node 0x5c (.node 0x9d .nil .nil) .nil))) (.node 0x15 (.node 0x25 (.node 0x40
    (.node 0x78 .nil .nil) .nil) (.node 0x55 (.node 0x9a .nil .nil) .nil)) (.node 0x32 (.node 0x4d
    (.node 0x8d .nil .nil) .nil) (.node 0x69 (.node 0xa0 .nil .nil) .nil)))) (.node 0xa
    (.node 0x13 (.node 0x22 (.node 0x3d (.node 0x77 .nil .nil) .nil) (.node 0x54
    (.node 0x97 .nil .nil) .nil)) (.node 0x2e (.node 0x4a (.node 0x85 .nil .nil) .nil) (.node 0x67
    (.node 0x9e .nil .nil) .nil))) (.node 0x1b (.node 0x27 (.node 0x44
    (.node 0x81 .nil .nil) .nil) (.node 0x58 (.node 0x9b .nil .nil) .nil)) (.node 0x35 (.node 0x50
    (.node 0x8e .nil .nil) .nil) (.node 0x70 (.node 0xa3 .nil .nil) .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 1] (.node [2, 1, 2, 1, 2, 1] (.node [2]
    (.node [1, 2, 2, 1, 1, 0] (.node [2, 1, 1, 2, 2, 1] .nil .nil) .nil) (.node [2, 2]
    (.node [2, 2, 2, 2, 2, 2, 3] .nil .nil) .nil)) (.node [2, 0] (.node [2, 1]
    (.node [0] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]
    (.node [0] .nil .nil) .nil))) (.node [2, 2, 3, 3, 3, 3] (.node [2, 1] (.node [2, 2, 2, 1]
    (.node [2, 1, 1, 2, 1, 2, 2, 2, 0] .nil .nil) .nil) (.node [2, 2, 1]
    (.node [3] .nil .nil) .nil)) (.node [2, 2, 1] (.node [2, 2, 1] (.node [0] .nil .nil) .nil)
    (.node [2, 2, 1, 1, 1, 2, 1] (.node [2, 1, 0] .nil .nil) .nil)))) (.node [2, 2, 1]
    (.node [2, 1] (.node [2, 2, 1] (.node [2, 2, 1] (.node [1] .nil .nil) .nil) (.node [0]
    (.node [1, 2, 0] .nil .nil) .nil)) (.node [1, 2, 1, 0] (.node [2, 2, 0]
    (.node [2, 2, 2, 2, 2, 1, 2, 2] .nil .nil) .nil) (.node [2, 1]
    (.node [1, 0] .nil .nil) .nil))) (.node [2, 2, 2, 2, 1, 0] (.node [2, 2, 2, 2, 3]
    (.node [2, 2, 2, 3] (.node [2, 2, 2] .nil .nil) .nil) (.node [2, 1, 2, 1]
    (.node [2, 1] .nil .nil) .nil)) (.node [2, 2] (.node [2, 1] (.node [2, 1] .nil .nil) .nil)
    (.node [2] (.node [1, 0] .nil .nil) .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0eff6 (.node 0x6dff81ffc0efdb (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0efdf (.node 0x6dff81ffc0fff6 .nil .nil) .nil) (.node 0x6dff81ffc0f75d
    (.node 0x6dff81ffc0fc39 .nil .nil) .nil)) (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0f7dd .nil .nil) .nil) (.node 0x6dff81ffc0ec39
    (.node 0x6dff81ffc0efde .nil .nil) .nil))) (.node 0x6dff81ffc0efde (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffdf (.node 0x6dff81ffc0eff6 .nil .nil) .nil) (.node 0x6dff81ffc0ffdf
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ffc0effe (.node 0x6dff81ffc0ff7c
    (.node 0x6dff81ffc0f7fd .nil .nil) .nil) (.node 0x6dff81ffc0ffdf
    (.node 0x6dff81ffc0efde .nil .nil) .nil)))) (.node 0x6dff81ffc0efde (.node 0x6dff81ffc0efde
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0efff (.node 0x6dff81ffc0eff7 .nil .nil) .nil)
    (.node 0x6dff81ffc0f7dd (.node 0x6dff81ffc0fff6 .nil .nil) .nil)) (.node 0x6dff81ffc0eff6
    (.node 0x6dff81ffc0eff6 (.node 0x6dff81ffc0f75d .nil .nil) .nil) (.node 0x6dff81ffc0ffdf
    (.node 0x6dff81ffc0eff6 .nil .nil) .nil))) (.node 0x6dff81ffc0ffd2 (.node 0x6dff81ffc0ff3f
    (.node 0x6c00807fc0f33b (.node 0x6dff81ffc0f758 .nil .nil) .nil) (.node 0x6dff81ffc0efff
    (.node 0x6dff81ffc0efff .nil .nil) .nil)) (.node 0x6dff81ffc0efd7 (.node 0x6dff81ffc0f75d
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0fff6
    (.node 0x6dff81ffc0efde .nil .nil) .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 163) (ForAllInputs (DataStorePre (π.pc code 163) (fun s => AddrMode.addr (.rip (π.rel32 code 38)) s ((π.pc code 163) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 163) (.rip (π.rel32 code 38)) 0x0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 4, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 160) (movR64M64Effect (π.pc code 160) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 160) (ForAllInputs (DataLoadPre (π.pc code 160) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 160) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 160) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 161) (ForAllInputs (DataStorePre (π.pc code 161) (fun s => AddrMode.addr (.rip (π.rel32 code 37)) s ((π.pc code 161) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 161) 0 (.rip (π.rel32 code 37))) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 158) (ForAllInputs (DataStorePre (π.pc code 158) (fun s => AddrMode.addr (.rip (π.rel32 code 36)) s ((π.pc code 158) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 158) 5 (.rip (π.rel32 code 36))) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 33, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b43 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 5, RegMap.args (entryMap (live 43)) 55⟩)

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 155) (cmpMImm8Effect (π.pc code 155) 3 32 (.base 0 .none) 0x26) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 155) (ForAllInputs (DataLoadPre (π.pc code 155) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 155) + BitVec.ofNat 64 3)) 4)) (cmpMImm8Effect (π.pc code 155) 3 32 (.base 0 .none) 0x26) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 43, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 154) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 155)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 154) (ForAllInputs (DataPushPre (π.pc code 154))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 155)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 155⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 42, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 151) (ForAllInputs (DataStorePre (π.pc code 151) (fun s => AddrMode.addr (.rip (π.rel32 code 34)) s ((π.pc code 151) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 151) 5 (.rip (π.rel32 code 34))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 56) (.out (π.pc code 152) (subR64Imm32Effect (π.pc code 152) 5 0x1000) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (subR64Imm32Effect (π.pc code 152) 5 0x1000) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 31, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 56), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 144) (xorR32R32Effect (π.pc code 144) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (xorR32R32Effect (π.pc code 144) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 145) (movR32Imm32Effect (π.pc code 145) 6 8 0xffffffff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (movR32Imm32Effect (π.pc code 145) 6 8 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 146) (movR32Imm32Effect (π.pc code 146) 5 1 0x32) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (movR32Imm32Effect (π.pc code 146) 5 1 0x32) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 147) (xorR32R32Effect (π.pc code 147) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (xorR32R32Effect (π.pc code 147) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 148) (movR64M64Effect (π.pc code 148) 7 (.rip (π.rel32 code 32))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 148) (ForAllInputs (DataLoadPre (π.pc code 148) (fun s => AddrMode.addr (.rip (π.rel32 code 32)) s ((π.pc code 148) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 148) 7 (.rip (π.rel32 code 32))) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 149) (movR32Imm32Effect (π.pc code 149) 5 6 0x1000) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (movR32Imm32Effect (π.pc code 149) 5 6 0x1000) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 150) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 151)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 150) (ForAllInputs (DataPushPre (π.pc code 150))) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 151)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 151⟩) #v[]
    (.terminate (.call ⟨.fn "__mmap", RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 67), (5, 5), (6, 65), (7, 63), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 40, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 142) (cmpR64R64Effect (π.pc code 142) 5 0) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 0] []) (.flag .ZF)) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (cmpR64R64Effect (π.pc code 142) 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b37 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 37)) 55⟩ { target := .local 38, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 133) (movR64R64Effect (π.pc code 133) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (movR64R64Effect (π.pc code 133) 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 134) (negR64Effect (π.pc code 134) 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (negR64Effect (π.pc code 134) 5) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 135) (andR32Imm32Effect (π.pc code 135) 6 5 0xfff) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (andR32Imm32Effect (π.pc code 135) 6 5 0xfff) (Reg.operands [.gpr 5] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 136) (addR64R64Effect (π.pc code 136) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[59, 0]
    (.letOp (n := 62) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (addR64R64Effect (π.pc code 136) 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[59, 0]
    (.letOp (n := 63) (.out (π.pc code 137) (movR64R64Effect (π.pc code 137) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 64) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (movR64R64Effect (π.pc code 137) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 65) (.exec (π.pc code 138) (ForAllInputs (DataStorePre (π.pc code 138) (fun s => AddrMode.addr (.rip (π.rel32 code 31)) s ((π.pc code 138) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 138) 5 (.rip (π.rel32 code 31))) (Reg.operands [.gpr 5] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 139) (addR64Imm32Effect (π.pc code 139) 5 0x2000) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[61]
    (.letOp (n := 67) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (addR64Imm32Effect (π.pc code 139) 5 0x2000) (Reg.operands [.gpr 5] [])) #v[61]
    (.letOp (n := 68) (.out (π.pc code 140) (movR64R64Effect (π.pc code 140) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[66]
    (.letOp (n := 69) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (movR64R64Effect (π.pc code 140) 7 5) (Reg.operands [.gpr 5] [])) #v[66]
    (.terminate (.br ⟨.local 37, RegMap.args [(0, 63), (2, 2), (3, 3), (4, 4), (5, 66), (6, 6), (7, 68), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b35 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 35)) 55⟩ { target := .local 36, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 129) (movR32Imm32Effect (π.pc code 129) 5 2 0xc) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (movR32Imm32Effect (π.pc code 129) 5 2 0xc) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 130) (movR64R64Effect (π.pc code 130) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (movR64R64Effect (π.pc code 130) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 131) (movR64R64Effect (π.pc code 131) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (movR64R64Effect (π.pc code 131) 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.terminate (.br ⟨.local 35, RegMap.args [(0, 59), (2, 55), (3, 3), (4, 4), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 120) (movR64M64Effect (π.pc code 120) 0 (.rip (π.rel32 code 27))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 120) (ForAllInputs (DataLoadPre (π.pc code 120) (fun s => AddrMode.addr (.rip (π.rel32 code 27)) s ((π.pc code 120) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 120) 0 (.rip (π.rel32 code 27))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 121) (ForAllInputs (DataStorePre (π.pc code 121) (fun s => AddrMode.addr (.rip (π.rel32 code 28)) s ((π.pc code 121) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 121) 5 (.rip (π.rel32 code 28))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 122) (ForAllInputs (DataStorePre (π.pc code 122) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 122) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 122) 0 (.base 5 (.d8 0x0))) (Reg.operands [.gpr 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 59) (.out (π.pc code 123) (movR64M64Effect (π.pc code 123) 0 (.rip (π.rel32 code 29))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 123) (ForAllInputs (DataLoadPre (π.pc code 123) (fun s => AddrMode.addr (.rip (π.rel32 code 29)) s ((π.pc code 123) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 123) 0 (.rip (π.rel32 code 29))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 124) (ForAllInputs (DataStorePre (π.pc code 124) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 124) + BitVec.ofNat 64 7)) 4)) (movM32Imm32Effect (π.pc code 124) 7 (.base 0 (.d8 0x10)) 0x65) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 62) (.out (π.pc code 125) (movR64M64Effect (π.pc code 125) 0 (.rip (π.rel32 code 30))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 63) (.exec (π.pc code 125) (ForAllInputs (DataLoadPre (π.pc code 125) (fun s => AddrMode.addr (.rip (π.rel32 code 30)) s ((π.pc code 125) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 125) 0 (.rip (π.rel32 code 30))) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.out (π.pc code 126) (leaR64Effect (π.pc code 126) 3 (.base 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (leaR64Effect (π.pc code 126) 3 (.base 0 (.d8 0x18))) (Reg.operands [.gpr 0] [])) #v[62]
    (.letOp (n := 66) (.out (π.pc code 127) (movR32Imm32Effect (π.pc code 127) 5 0 0x64) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 67) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (movR32Imm32Effect (π.pc code 127) 5 0 0x64) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 66), (1, 1), (2, 2), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 119) (ForAllInputs (DataStorePre (π.pc code 119) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 119) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 119) 5 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.terminate (.br ⟨.local 33, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 113) (leaR64Effect (π.pc code 113) 0 (.base 5 (.d32 0x1000))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (leaR64Effect (π.pc code 113) 0 (.base 5 (.d32 0x1000))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 114) (ForAllInputs (DataStorePre (π.pc code 114) (fun s => AddrMode.addr (.rip (π.rel32 code 24)) s ((π.pc code 114) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 114) 12 (.rip (π.rel32 code 24))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 115) (ForAllInputs (DataStorePre (π.pc code 115) (fun s => AddrMode.addr (.rip (π.rel32 code 25)) s ((π.pc code 115) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 115) 0 (.rip (π.rel32 code 25))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 116) (movR64M64Effect (π.pc code 116) 0 (.rip (π.rel32 code 26))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 116) (ForAllInputs (DataLoadPre (π.pc code 116) (fun s => AddrMode.addr (.rip (π.rel32 code 26)) s ((π.pc code 116) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 116) 0 (.rip (π.rel32 code 26))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 117) (testR64R64Effect (π.pc code 117) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 62) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (testR64R64Effect (π.pc code 117) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[59, 59]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 44, RegMap.args [(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 32, RegMap.args [(0, 59), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 112) (subR64Imm8Effect (π.pc code 112) 12 0x2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (subR64Imm8Effect (π.pc code 112) 12 0x2) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 31, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 105) (leaR64Effect (π.pc code 105) 5 (.base 0 (.d32 0x1000))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (leaR64Effect (π.pc code 105) 5 (.base 0 (.d32 0x1000))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 106) (leaR64Effect (π.pc code 106) 0 (.sib 12 none 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (leaR64Effect (π.pc code 106) 0 (.sib 12 none 0 (.d8 0xff))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.exec (π.pc code 107) (ForAllInputs (DataRmwPre (π.pc code 107) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 107) + BitVec.ofNat 64 8)) 8)) (addMImm8Effect (π.pc code 107) 8 64 (.rip (π.rel32 code 21)) 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 108) (ForAllInputs (DataStorePre (π.pc code 108) (fun s => AddrMode.addr (.rip (π.rel32 code 22)) s ((π.pc code 108) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 108) 5 (.rip (π.rel32 code 22))) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 109) (ForAllInputs (DataStorePre (π.pc code 109) (fun s => AddrMode.addr (.rip (π.rel32 code 23)) s ((π.pc code 109) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 109) 0 (.rip (π.rel32 code 23))) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 62) (.out (π.pc code 110) (testR32Imm32Effect (π.pc code 110) 6 5 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (testR32Imm32Effect (π.pc code 110) 6 5 0xfff) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 18, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 30, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 103) (cmpR64Imm8Effect (π.pc code 103) 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (cmpR64Imm8Effect (π.pc code 103) 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 92) (movR64M64Effect (π.pc code 92) 1 (.rip (π.rel32 code 19))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 92) (ForAllInputs (DataLoadPre (π.pc code 92) (fun s => AddrMode.addr (.rip (π.rel32 code 19)) s ((π.pc code 92) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 92) 1 (.rip (π.rel32 code 19))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 93) (xorR32R32Effect (π.pc code 93) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (xorR32R32Effect (π.pc code 93) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 94) (xorR32R32Effect (π.pc code 94) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (xorR32R32Effect (π.pc code 94) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 95) (xorR32R32Effect (π.pc code 95) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (xorR32R32Effect (π.pc code 95) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 96) (movR32Imm32Effect (π.pc code 96) 6 12 0x2) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (movR32Imm32Effect (π.pc code 96) 6 12 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 97) (movR32Imm32Effect (π.pc code 97) 6 8 0xffffffff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (movR32Imm32Effect (π.pc code 97) 6 8 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 98) (shlR64ClEffect (π.pc code 98) 3 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 12))) #v[63, 55]
    (.letOp (n := 68) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (shlR64ClEffect (π.pc code 98) 3 12) (Reg.operands [.gpr 12, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63, 55]
    (.letOp (n := 69) (.out (π.pc code 99) (movR32Imm32Effect (π.pc code 99) 5 1 0x22) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (movR32Imm32Effect (π.pc code 99) 5 1 0x22) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 100) (movR64R64Effect (π.pc code 100) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movR64R64Effect (π.pc code 100) 6 12) (Reg.operands [.gpr 12] [])) #v[67]
    (.letOp (n := 73) (.out (π.pc code 101) (shlR64Effect (π.pc code 101) 4 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[71]
    (.letOp (n := 74) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (shlR64Effect (π.pc code 101) 4 6 12) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[71]
    (.letOp (n := 75) (.out (π.pc code 102) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 103)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 76) (.exec (π.pc code 102) (ForAllInputs (DataPushPre (π.pc code 102))) (callEffect (fun _ => (π.sym "__mmap")) (π.pc code 103)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 77) (.const ⟨64, π.pc code 103⟩) #v[]
    (.terminate (.call ⟨.fn "__mmap", RegMap.args [(0, 0), (1, 69), (2, 59), (3, 3), (4, 75), (5, 5), (6, 73), (7, 61), (8, 65), (9, 57), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78⟩ { target := .local 28, kept := #v[], arity := rfl, guard := some (Fin.last 77) }))))))))))))))))))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (movR64M64Effect (π.pc code 88) 12 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 88) (ForAllInputs (DataLoadPre (π.pc code 88) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 88) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 88) 12 (.rip (π.rel32 code 17))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 89) (ForAllInputs (DataStorePre (π.pc code 89) (fun s => AddrMode.addr (.rip (π.rel32 code 18)) s ((π.pc code 89) + BitVec.ofNat 64 11)) 8)) (movM64Imm32Effect (π.pc code 89) (.rip (π.rel32 code 18)) 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.out (π.pc code 90) (testR64R64Effect (π.pc code 90) 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 59) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (testR64R64Effect (π.pc code 90) 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[55, 55]
    (.letOp (n := 60) (.pure (condOp 5)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 85) (movR64R64Effect (π.pc code 85) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (movR64R64Effect (π.pc code 85) 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 86) (cmpR64R64Effect (π.pc code 86) 7 0) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 0] []) (.flag .ZF)) #v[7, 0]
    (.letOp (n := 58) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (cmpR64R64Effect (π.pc code 86) 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b24 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 24)) 55⟩ { target := .local 25, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (leaR64Effect (π.pc code 82) 7 (.base 0 (.d32 0x1000))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (leaR64Effect (π.pc code 82) 7 (.base 0 (.d32 0x1000))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 83) (movR32Imm32Effect (π.pc code 83) 5 0 0xc) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR32Imm32Effect (π.pc code 83) 5 0 0xc) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 57), (2, 2), (3, 3), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 80) (testR64R64Effect (π.pc code 80) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (testR64R64Effect (π.pc code 80) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 34, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 23, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (movR64M64Effect (π.pc code 77) 0 (.rip (π.rel32 code 16))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 77) (ForAllInputs (DataLoadPre (π.pc code 77) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 77) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 77) 0 (.rip (π.rel32 code 16))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 78) (cmpR64Imm8Effect (π.pc code 78) 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (cmpR64Imm8Effect (π.pc code 78) 0 0xff) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 27, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 22, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (movR64M64Effect (π.pc code 74) 0 (.rip (π.rel32 code 15))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 74) (ForAllInputs (DataLoadPre (π.pc code 74) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 74) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 74) 0 (.rip (π.rel32 code 15))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 75) (leaR64Effect (π.pc code 75) 12 (.base 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (leaR64Effect (π.pc code 75) 12 (.base 0 (.d8 0xff))) (Reg.operands [.gpr 0] [])) #v[55]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (testR32R32Effect (π.pc code 72) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (testR32R32Effect (π.pc code 72) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (movR32Imm32Effect (π.pc code 68) 5 2 0x3) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (movR32Imm32Effect (π.pc code 68) 5 2 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 69) (movR32Imm32Effect (π.pc code 69) 5 6 0x1000) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (movR32Imm32Effect (π.pc code 69) 5 6 0x1000) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 70) (movR64R64Effect (π.pc code 70) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (movR64R64Effect (π.pc code 70) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 71) (callEffect (fun _ => (π.sym "__mprotect")) (π.pc code 72)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 71) (ForAllInputs (DataPushPre (π.pc code 71))) (callEffect (fun _ => (π.sym "__mprotect")) (π.pc code 72)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 72⟩) #v[]
    (.terminate (.call ⟨.fn "__mprotect", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 61), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (movR64M64Effect (π.pc code 64) 5 (.rip (π.rel32 code 13))) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 64) (ForAllInputs (DataLoadPre (π.pc code 64) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 64) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 64) 5 (.rip (π.rel32 code 13))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 65) (subR64Imm8Effect (π.pc code 65) 12 0x1) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12] []) (.reg (.gpr 12))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (subR64Imm8Effect (π.pc code 65) 12 0x1) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 66) (testR32Imm32Effect (π.pc code 66) 6 5 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (testR32Imm32Effect (π.pc code 66) 6 5 0xfff) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (movR64M64Effect (π.pc code 61) 12 (.rip (π.rel32 code 12))) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 61) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 61) 12 (.rip (π.rel32 code 12))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 62) (testR64R64Effect (π.pc code 62) 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (testR64R64Effect (π.pc code 62) 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 55) (ForAllInputs (DataStorePre (π.pc code 55) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 55) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 55) 0 (.rip (π.rel32 code 10))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 56) (.out (π.pc code 56) (pxorXmmXmmEffect (π.pc code 56) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 57) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (pxorXmmXmmEffect (π.pc code 56) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 58) (.out (π.pc code 57) (leaR64Effect (π.pc code 57) 0 (.base 3 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 59) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (leaR64Effect (π.pc code 57) 0 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 58) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 58) 0 (.rip (π.rel32 code 11))) (Reg.operands [.gpr 0] [])) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 59) (ForAllInputs (DataStorePre (π.pc code 59) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 59) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 59) 3 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[56, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movR64M64Effect (π.pc code 53) 3 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 53) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 53) 3 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 54) (subR64Imm8Effect (π.pc code 54) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (subR64Imm8Effect (π.pc code 54) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (movR64M64Effect (π.pc code 50) 0 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 50) (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 50) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 50) 0 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 51) (testR64R64Effect (π.pc code 51) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (testR64R64Effect (π.pc code 51) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 16, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 46) (ForAllInputs (DataStorePre (π.pc code 46) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 46) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 46) 10 (.rip (π.rel32 code 6)) 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 56) (.out (π.pc code 47) (movR64M64Effect (π.pc code 47) 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 47) (ForAllInputs (DataLoadPre (π.pc code 47) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 47) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 47) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 48) (ForAllInputs (DataStorePre (π.pc code 48) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 48) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 48) 0 (.rip (π.rel32 code 7))) (Reg.operands [.gpr 0] [])) #v[56]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 56), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movR64M64Effect (π.pc code 44) 2 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 44) (ForAllInputs (DataLoadPre (π.pc code 44) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 44) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 44) 2 (.rip (π.rel32 code 5))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64M64Effect (π.pc code 39) 6 (.sib 2 (some 3) 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2, .gpr 3] []) (.reg (.gpr 6))) #v[2, 3]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.sib 2 (some 3) 0 (.d8 0x8)) s ((π.pc code 39) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 39) 6 (.sib 2 (some 3) 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[2, 3]
    (.letOp (n := 57) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 41) (movR32Imm32Effect (π.pc code 41) 5 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR32Imm32Effect (π.pc code 41) 5 2 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 42) (addR64Imm8Effect (π.pc code 42) 6 0x8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (addR64Imm8Effect (π.pc code 42) 6 0x8) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 43) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 44)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 43) (ForAllInputs (DataPushPre (π.pc code 43))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 44)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 44⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 63), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (cmpR64Imm8Effect (π.pc code 37) 0 0x19) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (cmpR64Imm8Effect (π.pc code 37) 0 0x19) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movR64M64Effect (π.pc code 34) 0 (.sib 2 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 3] []) (.reg (.gpr 0))) #v[2, 3]
    (.letOp (n := 56) (.exec (π.pc code 34) (ForAllInputs (DataLoadPre (π.pc code 34) (fun s => AddrMode.addr (.sib 2 (some 3) 0 .none) s ((π.pc code 34) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 34) 0 (.sib 2 (some 3) 0 .none)) (Reg.operands [.gpr 2, .gpr 3] [])) #v[2, 3]
    (.letOp (n := 57) (.out (π.pc code 35) (testR64R64Effect (π.pc code 35) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (testR64R64Effect (π.pc code 35) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 12, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 9, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (addR64Imm8Effect (π.pc code 33) 3 0x10) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (addR64Imm8Effect (π.pc code 33) 3 0x10) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 8, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (leaR64Effect (π.pc code 27) 5 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (leaR64Effect (π.pc code 27) 5 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 28) (movR64M64Effect (π.pc code 28) 2 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 28) (ForAllInputs (DataLoadPre (π.pc code 28) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 28) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 28) 2 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 29) (xorR32R32Effect (π.pc code 29) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (xorR32R32Effect (π.pc code 29) 2 3 3) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 30) (imulR64R64Imm32Effect (π.pc code 30) 7 0 5 0x41c64e6d) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (imulR64R64Imm32Effect (π.pc code 30) 7 0 5 0x41c64e6d) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 31) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 31) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[61, 4]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 61), (1, 1), (2, 57), (3, 59), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (addR64Imm8Effect (π.pc code 21) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (addR64Imm8Effect (π.pc code 21) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 23) (popR64Effect (π.pc code 23) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 23) (popR64Effect (π.pc code 23) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 23) (ForAllInputs (DataPopPre (π.pc code 23))) (popR64Effect (π.pc code 23) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 24) (popR64Effect (π.pc code 24) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 24) (popR64Effect (π.pc code 24) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 24) (ForAllInputs (DataPopPre (π.pc code 24))) (popR64Effect (π.pc code 24) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 25) (popR64Effect (π.pc code 25) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 25) (popR64Effect (π.pc code 25) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 25) (ForAllInputs (DataPopPre (π.pc code 25))) (popR64Effect (π.pc code 25) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 26) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[66]
    (.letOp (n := 69) (.out (π.pc code 26) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 26) (ForAllInputs (DataRetPre (π.pc code 26))) (retEffect) (Reg.operands [.gpr 4] [])) #v[66]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71) (some ⟨68, by decide⟩))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (pxorXmmXmmEffect (π.pc code 19) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (pxorXmmXmmEffect (π.pc code 19) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 20) + BitVec.ofNat 64 3)) 16)) (movupsM128XmmEffect (π.pc code 20) 3 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[55, 3]
    (.terminate (.br ⟨.local 5, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movR64M64Effect (π.pc code 13) 2 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 13) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 13) 2 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.base 2 (.d8 0x8)) s ((π.pc code 14) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 14) 0 (.base 2 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 55]
    (.letOp (n := 58) (.out (π.pc code 15) (movR64M64Effect (π.pc code 15) 2 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 59) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 15) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 15) 2 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 16) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 16) 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[58, 0]
    (.letOp (n := 61) (.out (π.pc code 17) (cmpR64M64Effect (π.pc code 17) 3 (.rip (π.rel32 code 2))) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 17) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 17) 3 (.rip (π.rel32 code 2))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 58), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 58), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 10) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 11) (cmpR64R64Effect (π.pc code 11) 3 0) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 0] []) (.flag .ZF)) #v[3, 55]
    (.letOp (n := 58) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR64R64Effect (π.pc code 11) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 46, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movR64M64Effect (π.pc code 7) 3 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 7) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 7) 3 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 8) (testR64R64Effect (π.pc code 8) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (testR64R64Effect (π.pc code 8) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 13, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[57, 3]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 61) (.out (π.pc code 3) (subR64Imm8Effect (π.pc code 3) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (subR64Imm8Effect (π.pc code 3) 4 0x10) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 4) (movR32M32LowEffect (π.pc code 4) 0 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 4) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 4) 0 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (testR32R32Effect (π.pc code 5) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[63, 63]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR32R32Effect (π.pc code 5) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[63, 63]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 6, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 1, RegMap.args [(0, 63), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) (.node (b39 π) .nil .nil) .nil)) (.node (b11 π) (.node
    (b19 π) (.node (b35 π) .nil .nil) .nil) (.node (b27 π) (.node (b43 π) .nil .nil) .nil)))
    (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π)
    (.node (b41 π) .nil .nil) .nil)) (.node (b13 π) (.node (b21 π) (.node (b37 π) .nil .nil) .nil)
    (.node (b29 π) (.node (b45 π) .nil .nil) .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) (.node (b32 π) .nil .nil) .nil) (.node (b24 π) (.node (b40 π) .nil .nil) .nil))
    (.node (b12 π) (.node (b20 π) (.node (b36 π) .nil .nil) .nil) (.node (b28 π) (.node
    (b44 π) .nil .nil) .nil))) (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node
    (b34 π) .nil .nil) .nil) (.node (b26 π) (.node (b42 π) .nil .nil) .nil)) (.node (b14 π) (.node
    (b22 π) (.node (b38 π) .nil .nil) .nil) (.node (b30 π) (.node (b46 π) .nil .nil) .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__malloc_alloc_meta", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4069e0 : Nat := 0
noncomputable abbrev block_0x4069f2 : Nat := 1
noncomputable abbrev block_0x406a02 : Nat := 2
noncomputable abbrev block_0x406a0f : Nat := 3
noncomputable abbrev block_0x406a29 : Nat := 4
noncomputable abbrev block_0x406a30 : Nat := 5
noncomputable abbrev block_0x406a3c : Nat := 6
noncomputable abbrev block_0x406a60 : Nat := 7
noncomputable abbrev block_0x406a64 : Nat := 8
noncomputable abbrev block_0x406a6d : Nat := 9
noncomputable abbrev block_0x406a73 : Nat := 10
noncomputable abbrev block_0x406a89 : Nat := 11
noncomputable abbrev block_0x406a92 : Nat := 12
noncomputable abbrev block_0x406aad : Nat := 13
noncomputable abbrev block_0x406ab9 : Nat := 14
noncomputable abbrev block_0x406ac4 : Nat := 15
noncomputable abbrev block_0x406ae2 : Nat := 16
noncomputable abbrev block_0x406aee : Nat := 17
noncomputable abbrev block_0x406b05 : Nat := 18
noncomputable abbrev block_0x406b17 : Nat := 19
noncomputable abbrev block_0x406b1f : Nat := 20
noncomputable abbrev block_0x406b2f : Nat := 21
noncomputable abbrev block_0x406b3c : Nat := 22
noncomputable abbrev block_0x406b45 : Nat := 23
noncomputable abbrev block_0x406b51 : Nat := 24
noncomputable abbrev block_0x406b53 : Nat := 25
noncomputable abbrev block_0x406b5f : Nat := 26
noncomputable abbrev block_0x406b7a : Nat := 27
noncomputable abbrev block_0x406ba8 : Nat := 28
noncomputable abbrev block_0x406bb2 : Nat := 29
noncomputable abbrev block_0x406be0 : Nat := 30
noncomputable abbrev block_0x406be4 : Nat := 31
noncomputable abbrev block_0x406c09 : Nat := 32
noncomputable abbrev block_0x406c0d : Nat := 33
noncomputable abbrev block_0x406c42 : Nat := 34
noncomputable abbrev block_0x406c4d : Nat := 35
noncomputable abbrev block_0x406c4f : Nat := 36
noncomputable abbrev block_0x406c72 : Nat := 37
noncomputable abbrev block_0x406c74 : Nat := 38
noncomputable abbrev block_0x406c7d : Nat := 39
noncomputable abbrev block_0x406c9e : Nat := 40
noncomputable abbrev block_0x406cb1 : Nat := 41
noncomputable abbrev block_0x406cb6 : Nat := 42
noncomputable abbrev block_0x406cbf : Nat := 43
noncomputable abbrev block_0x406cc4 : Nat := 44
noncomputable abbrev block_0x406cd0 : Nat := 45
noncomputable abbrev block_0x406ce0 : Nat := 46

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 47 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 47 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__malloc_alloc_meta
