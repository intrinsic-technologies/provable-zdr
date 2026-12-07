/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Divps
import X86Proofs.Lift.Generated.Footprints.Divss
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Maxss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movhps
import X86Proofs.Lift.Generated.Footprints.Movlps
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Shufps
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.sample_part_0

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x56, 0x49, 0x89, 0xF6, 0x41, 0x55, 0x41, 0x54, 0x49, 0x89, 0xFC, 0x55, 0x53,
    0x48, 0x83, 0xEC, 0x18, 0x8B, 0x2F, 0x85, 0xED, 0x0F, 0x8E, 0xE3, 0x01, 0x00, 0x00, 0xB9, 0x01,
    0x00, 0x00, 0x00, 0x83, 0xFD, 0x01, 0x0F, 0x84, 0xB4, 0x02, 0x00, 0x00, 0x48, 0x63, 0xCD, 0x89,
    0xEA, 0x48, 0x8D, 0x04, 0x8E, 0x48, 0x8D, 0x77, 0x10, 0x48, 0x39, 0xC6, 0x73, 0x0D, 0x48, 0x8D,
    0x47, 0x14, 0x49, 0x39, 0xC6, 0x0F, 0x82, 0x95, 0x02, 0x00, 0x00, 0x8D, 0x45, 0xFF, 0x89, 0x44,
    0x24, 0x0C, 0x83, 0xF8, 0x02, 0x0F, 0x86, 0xDD, 0x02, 0x00, 0x00, 0x89, 0xEA, 0xF3, 0x41, 0x0F,
    0x10, 0x4C, 0x24, 0x10, 0x4C, 0x89, 0xF0, 0xC1, 0xEA, 0x02, 0x48, 0xC1, 0xE2, 0x04, 0x0F, 0xC6,
    0xC9, 0x00, 0x4C, 0x01, 0xF2, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x0F, 0x10, 0x00, 0x48, 0x83, 0xC0, 0x10, 0x0F, 0x5E, 0xC1, 0x0F, 0x11, 0x40, 0xF0, 0x48, 0x39,
    0xC2, 0x75, 0xED, 0x89, 0xE8, 0x83, 0xE0, 0xFC, 0x89, 0xC6, 0x39, 0xC5, 0x74, 0x48, 0x89, 0xEA,
    0x29, 0xC2, 0x83, 0xFA, 0x01, 0x74, 0x2A, 0xF3, 0x41, 0x0F, 0x10, 0x4C, 0x24, 0x10, 0xF3, 0x41,
    0x0F, 0x7E, 0x04, 0xB6, 0x0F, 0xC6, 0xC9, 0xE0, 0x0F, 0x16, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x0F,
    0x5E, 0xC1, 0x41, 0x0F, 0x13, 0x04, 0xB6, 0xF6, 0xC2, 0x01, 0x74, 0x1A, 0x83, 0xE2, 0xFE, 0x01,
    0xD0, 0x48, 0x98, 0x49, 0x8D, 0x04, 0x86, 0xF3, 0x0F, 0x10, 0x00, 0xF3, 0x41, 0x0F, 0x5E, 0x44,
    0x24, 0x10, 0xF3, 0x0F, 0x11, 0x00, 0xF3, 0x41, 0x0F, 0x10, 0x0E, 0x8D, 0x55, 0xFE, 0x49, 0x8D,
    0x46, 0x04, 0x49, 0x8D, 0x54, 0x96, 0x08, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xF3, 0x0F, 0x10, 0x00, 0x48, 0x83, 0xC0, 0x04, 0xF3, 0x0F, 0x5F, 0xC1, 0x0F, 0x28, 0xC8, 0x48,
    0x39, 0xC2, 0x75, 0xEC, 0x4D, 0x89, 0xF7, 0x4D, 0x8D, 0x2C, 0x8E, 0x66, 0x0F, 0xEF, 0xD2, 0x4C,
    0x89, 0xF3, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x00,
    0xF3, 0x0F, 0x10, 0x03, 0xF3, 0x0F, 0x11, 0x54, 0x24, 0x08, 0x48, 0x83, 0xC3, 0x04, 0xF3, 0x0F,
    0x11, 0x4C, 0x24, 0x04, 0xF3, 0x0F, 0x5C, 0xC1, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x10,
    0x54, 0x24, 0x08, 0xF3, 0x0F, 0x10, 0x4C, 0x24, 0x04, 0xF3, 0x0F, 0x11, 0x43, 0xFC, 0x49, 0x39,
    0xDD, 0xF3, 0x0F, 0x58, 0xD0, 0x75, 0xC9, 0x83, 0x7C, 0x24, 0x0C, 0x02, 0x0F, 0x86, 0xBD, 0x01,
    0x00, 0x00, 0x89, 0xE8, 0x0F, 0x28, 0xCA, 0xC1, 0xE8, 0x02, 0x0F, 0xC6, 0xC9, 0x00, 0x48, 0xC1,
    0xE0, 0x04, 0x4C, 0x01, 0xF0, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x41, 0x0F, 0x10, 0x07, 0x49, 0x83, 0xC7, 0x10, 0x0F, 0x5E, 0xC1, 0x41, 0x0F, 0x11, 0x47, 0xF0,
    0x49, 0x39, 0xC7, 0x75, 0xEB, 0x89, 0xE8, 0x83, 0xE0, 0xFC, 0x89, 0xC2, 0x39, 0xE8, 0x74, 0x41,
    0x89, 0xE9, 0x29, 0xD1, 0x83, 0xF9, 0x01, 0x74, 0x26, 0xF3, 0x41, 0x0F, 0x7E, 0x04, 0x96, 0x0F,
    0x28, 0xCA, 0x0F, 0xC6, 0xC9, 0xE0, 0x0F, 0x16, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x5E, 0xC1,
    0x41, 0x0F, 0x13, 0x04, 0x96, 0xF6, 0xC1, 0x01, 0x74, 0x17, 0x83, 0xE1, 0xFE, 0x01, 0xC8, 0x48,
    0x98, 0x49, 0x8D, 0x04, 0x86, 0xF3, 0x0F, 0x10, 0x00, 0xF3, 0x0F, 0x5E, 0xC2, 0xF3, 0x0F, 0x11,
    0x00, 0x49, 0x8B, 0x54, 0x24, 0x18, 0xF3, 0x41, 0x0F, 0x10, 0x44, 0x24, 0x14, 0x66, 0x0F, 0xEF,
    0xD2, 0x66, 0x0F, 0xEF, 0xC9, 0x48, 0x89, 0xD0, 0x48, 0xC1, 0xE8, 0x0C, 0x48, 0x31, 0xD0, 0x48,
    0x89, 0xC2, 0x48, 0xC1, 0xE2, 0x19, 0x48, 0x31, 0xC2, 0x48, 0x89, 0xD0, 0x48, 0xC1, 0xE8, 0x1B,
    0x48, 0x31, 0xD0, 0x48, 0xBA, 0x1D, 0xDD, 0x6C, 0x4F, 0x91, 0xF4, 0x45, 0x25, 0x49, 0x89, 0x44,
    0x24, 0x18, 0x48, 0x0F, 0xAF, 0xC2, 0x48, 0xC1, 0xE8, 0x28, 0x0F, 0x2F, 0xD0, 0xF3, 0x0F, 0x2A,
    0xC8, 0xF3, 0x0F, 0x59, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x73, 0x09, 0x0F, 0x2F, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x72, 0x5C, 0x85, 0xED, 0x7E, 0x40, 0x48, 0x63, 0xD5, 0x31, 0xC0, 0x66, 0x0F, 0xEF,
    0xC0, 0xEB, 0x16, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x90,
    0x48, 0x83, 0xC0, 0x01, 0x48, 0x39, 0xC2, 0x74, 0x1F, 0xF3, 0x41, 0x0F, 0x58, 0x04, 0x86, 0x0F,
    0x2F, 0xC1, 0x76, 0xEC, 0x48, 0x83, 0xC4, 0x18, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E,
    0x41, 0x5F, 0xC3, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x18, 0x8D, 0x45, 0xFF, 0x5B,
    0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x49, 0x8B, 0x54, 0x24, 0x08, 0x48, 0x83, 0xC4, 0x18, 0x89, 0xEE, 0x4C, 0x89, 0xF7, 0x5B, 0x5D,
    0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xE9, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x00,
    0x4C, 0x89, 0xF0, 0x49, 0x8D, 0x14, 0x8E, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x00,
    0xF3, 0x0F, 0x10, 0x00, 0x48, 0x83, 0xC0, 0x04, 0xF3, 0x41, 0x0F, 0x5E, 0x44, 0x24, 0x10, 0xF3,
    0x0F, 0x11, 0x40, 0xFC, 0x48, 0x39, 0xD0, 0x75, 0xE7, 0xF3, 0x41, 0x0F, 0x10, 0x0E, 0x83, 0xFD,
    0x01, 0x74, 0x1E, 0x8D, 0x45, 0xFF, 0x89, 0x44, 0x24, 0x0C, 0xE9, 0xBC, 0xFD, 0xFF, 0xFF, 0x31,
    0xD2, 0x31, 0xC0, 0xE9, 0x88, 0xFE, 0xFF, 0xFF, 0x31, 0xF6, 0x31, 0xC0, 0xE9, 0x66, 0xFD, 0xFF,
    0xFF, 0x31, 0xC0, 0x89, 0x44, 0x24, 0x0C, 0xE9, 0xC8, 0xFD, 0xFF, 0xFF]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 3), (0x7, 2), (0x9, 2), (0xb, 3), (0xe, 1), (0xf, 1),
    (0x10, 4), (0x14, 2), (0x16, 2), (0x18, 6), (0x1e, 5), (0x23, 3), (0x26, 6), (0x2c, 3),
    (0x2f, 2), (0x31, 4), (0x35, 4), (0x39, 3), (0x3c, 2), (0x3e, 4), (0x42, 3), (0x45, 6),
    (0x4b, 3), (0x4e, 4), (0x52, 3), (0x55, 6), (0x5b, 2), (0x5d, 7), (0x64, 3), (0x67, 3),
    (0x6a, 4), (0x6e, 4), (0x72, 3), (0x75, 11), (0x80, 3), (0x83, 4), (0x87, 3), (0x8a, 4),
    (0x8e, 3), (0x91, 2), (0x93, 2), (0x95, 3), (0x98, 2), (0x9a, 2), (0x9c, 2), (0x9e, 2),
    (0xa0, 2), (0xa2, 3), (0xa5, 2), (0xa7, 7), (0xae, 6), (0xb4, 4), (0xb8, 7), (0xbf, 3),
    (0xc2, 5), (0xc7, 3), (0xca, 2), (0xcc, 3), (0xcf, 2), (0xd1, 2), (0xd3, 4), (0xd7, 4),
    (0xdb, 7), (0xe2, 4), (0xe6, 5), (0xeb, 3), (0xee, 4), (0xf2, 5), (0xf7, 9), (0x100, 4),
    (0x104, 4), (0x108, 4), (0x10c, 3), (0x10f, 3), (0x112, 2), (0x114, 3), (0x117, 4), (0x11b, 4),
    (0x11f, 3), (0x122, 11), (0x12d, 3), (0x130, 4), (0x134, 6), (0x13a, 4), (0x13e, 6), (0x144, 4),
    (0x148, 5), (0x14d, 6), (0x153, 6), (0x159, 5), (0x15e, 3), (0x161, 4), (0x165, 2), (0x167, 5),
    (0x16c, 6), (0x172, 2), (0x174, 3), (0x177, 3), (0x17a, 4), (0x17e, 4), (0x182, 3), (0x185, 11),
    (0x190, 11), (0x19b, 5), (0x1a0, 4), (0x1a4, 4), (0x1a8, 3), (0x1ab, 5), (0x1b0, 3), (0x1b3, 2),
    (0x1b5, 2), (0x1b7, 3), (0x1ba, 2), (0x1bc, 2), (0x1be, 2), (0x1c0, 2), (0x1c2, 2), (0x1c4, 3),
    (0x1c7, 2), (0x1c9, 6), (0x1cf, 3), (0x1d2, 4), (0x1d6, 7), (0x1dd, 3), (0x1e0, 5), (0x1e5, 3),
    (0x1e8, 2), (0x1ea, 3), (0x1ed, 2), (0x1ef, 2), (0x1f1, 4), (0x1f5, 4), (0x1f9, 4), (0x1fd, 4),
    (0x201, 5), (0x206, 7), (0x20d, 4), (0x211, 4), (0x215, 3), (0x218, 4), (0x21c, 3), (0x21f, 3),
    (0x222, 4), (0x226, 3), (0x229, 3), (0x22c, 4), (0x230, 3), (0x233, 10), (0x23d, 5), (0x242, 4),
    (0x246, 4), (0x24a, 3), (0x24d, 4), (0x251, 8), (0x259, 2), (0x25b, 7), (0x262, 2), (0x264, 2),
    (0x266, 2), (0x268, 3), (0x26b, 2), (0x26d, 4), (0x271, 2), (0x280, 4), (0x284, 3), (0x287, 2),
    (0x289, 6), (0x28f, 3), (0x292, 2), (0x294, 4), (0x298, 1), (0x299, 1), (0x29a, 2), (0x29c, 2),
    (0x29e, 2), (0x2a0, 2), (0x2a2, 1), (0x2a8, 4), (0x2ac, 3), (0x2af, 1), (0x2b0, 1), (0x2b1, 2),
    (0x2b3, 2), (0x2b5, 2), (0x2b7, 2), (0x2b9, 1), (0x2c0, 5), (0x2c5, 4), (0x2c9, 2), (0x2cb, 3),
    (0x2ce, 1), (0x2cf, 1), (0x2d0, 2), (0x2d2, 2), (0x2d4, 2), (0x2d6, 2), (0x2d8, 5), (0x2e0, 3),
    (0x2e3, 4), (0x2e7, 11), (0x2f2, 11), (0x2fd, 3), (0x300, 4), (0x304, 4), (0x308, 7),
    (0x30f, 5), (0x314, 3), (0x317, 2), (0x319, 5), (0x31e, 3), (0x321, 2), (0x323, 3), (0x326, 4),
    (0x32a, 5), (0x32f, 2), (0x331, 2), (0x333, 5), (0x338, 2), (0x33a, 2), (0x33c, 5), (0x341, 2),
    (0x343, 4), (0x347, 5)]
  relocs := [⟨0xbb, .pc32, ".rodata", 1948⟩, ⟨0x149, .plt32, "expf", (-4)⟩,
    ⟨0x1d9, .pc32, ".rodata", 1948⟩, ⟨0x255, .pc32, ".rodata", 1868⟩,
    ⟨0x25e, .pc32, ".rodata", 1948⟩, ⟨0x2d9, .plt32, "sample_topp", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0xf (.node 0x2c (.node 0x67 (.node 0xd7
    (.node 0x1e5 .nil .nil) (.node 0x2cb .nil .nil)) (.node 0x167 (.node 0x264 .nil .nil)
    (.node 0x343 .nil .nil))) (.node 0x9e (.node 0x11b (.node 0x21f .nil .nil)
    (.node 0x30f .nil .nil)) (.node 0x1b3 (.node 0x29c .nil .nil) .nil))) (.node 0x45 (.node 0x8a
    (.node 0x100 (.node 0x1fd .nil .nil) (.node 0x2e0 .nil .nil)) (.node 0x185
    (.node 0x287 .nil .nil) .nil)) (.node 0xbf (.node 0x144 (.node 0x242 .nil .nil)
    (.node 0x32a .nil .nil)) (.node 0x1c4 (.node 0x2b1 .nil .nil) .nil)))) (.node 0x18 (.node 0x39
    (.node 0x75 (.node 0xeb (.node 0x1ef .nil .nil) (.node 0x2d2 .nil .nil)) (.node 0x177
    (.node 0x26d .nil .nil) .nil)) (.node 0xa7 (.node 0x130 (.node 0x22c .nil .nil)
    (.node 0x31e .nil .nil)) (.node 0x1bc (.node 0x2a8 .nil .nil) .nil))) (.node 0x55 (.node 0x95
    (.node 0x10f (.node 0x211 .nil .nil) (.node 0x2fd .nil .nil)) (.node 0x1a4
    (.node 0x294 .nil .nil) .nil)) (.node 0xcc (.node 0x159 (.node 0x251 .nil .nil)
    (.node 0x338 .nil .nil)) (.node 0x1d2 (.node 0x2b9 .nil .nil) .nil))))) (.node 0xb (.node 0x14
    (.node 0x31 (.node 0x6e (.node 0xe2 (.node 0x1ea .nil .nil) (.node 0x2cf .nil .nil))
    (.node 0x172 (.node 0x268 .nil .nil) .nil)) (.node 0xa2 (.node 0x122 (.node 0x226 .nil .nil)
    (.node 0x317 .nil .nil)) (.node 0x1b7 (.node 0x2a0 .nil .nil) .nil))) (.node 0x4e (.node 0x91
    (.node 0x108 (.node 0x206 .nil .nil) (.node 0x2e7 .nil .nil)) (.node 0x19b
    (.node 0x28f .nil .nil) .nil)) (.node 0xc7 (.node 0x14d (.node 0x24a .nil .nil)
    (.node 0x331 .nil .nil)) (.node 0x1c9 (.node 0x2b5 .nil .nil) .nil)))) (.node 0x23 (.node 0x3e
    (.node 0x83 (.node 0xf2 (.node 0x1f5 .nil .nil) (.node 0x2d6 .nil .nil)) (.node 0x17e
    (.node 0x280 .nil .nil) .nil)) (.node 0xb4 (.node 0x13a (.node 0x233 .nil .nil)
    (.node 0x323 .nil .nil)) (.node 0x1c0 (.node 0x2af .nil .nil) .nil))) (.node 0x5d (.node 0x9a
    (.node 0x114 (.node 0x218 .nil .nil) (.node 0x304 .nil .nil)) (.node 0x1ab
    (.node 0x299 .nil .nil) .nil)) (.node 0xd1 (.node 0x161 (.node 0x25b .nil .nil)
    (.node 0x33c .nil .nil)) (.node 0x1dd (.node 0x2c5 .nil .nil) .nil)))))) (.node 0x4 (.node 0x9
    (.node 0x10 (.node 0x2f (.node 0x6a (.node 0xdb (.node 0x1e8 .nil .nil)
    (.node 0x2ce .nil .nil)) (.node 0x16c (.node 0x266 .nil .nil) (.node 0x347 .nil .nil)))
    (.node 0xa0 (.node 0x11f (.node 0x222 .nil .nil) (.node 0x314 .nil .nil)) (.node 0x1b5
    (.node 0x29e .nil .nil) .nil))) (.node 0x4b (.node 0x8e (.node 0x104 (.node 0x201 .nil .nil)
    (.node 0x2e3 .nil .nil)) (.node 0x190 (.node 0x289 .nil .nil) .nil)) (.node 0xc2 (.node 0x148
    (.node 0x246 .nil .nil) (.node 0x32f .nil .nil)) (.node 0x1c7 (.node 0x2b3 .nil .nil) .nil))))
    (.node 0x1e (.node 0x3c (.node 0x80 (.node 0xee (.node 0x1f1 .nil .nil)
    (.node 0x2d4 .nil .nil)) (.node 0x17a (.node 0x271 .nil .nil) .nil)) (.node 0xae (.node 0x134
    (.node 0x230 .nil .nil) (.node 0x321 .nil .nil)) (.node 0x1be (.node 0x2ac .nil .nil) .nil)))
    (.node 0x5b (.node 0x98 (.node 0x112 (.node 0x215 .nil .nil) (.node 0x300 .nil .nil))
    (.node 0x1a8 (.node 0x298 .nil .nil) .nil)) (.node 0xcf (.node 0x15e (.node 0x259 .nil .nil)
    (.node 0x33a .nil .nil)) (.node 0x1d6 (.node 0x2c0 .nil .nil) .nil))))) (.node 0xe (.node 0x16
    (.node 0x35 (.node 0x72 (.node 0xe6 (.node 0x1ed .nil .nil) (.node 0x2d0 .nil .nil))
    (.node 0x174 (.node 0x26b .nil .nil) .nil)) (.node 0xa5 (.node 0x12d (.node 0x229 .nil .nil)
    (.node 0x319 .nil .nil)) (.node 0x1ba (.node 0x2a2 .nil .nil) .nil))) (.node 0x52 (.node 0x93
    (.node 0x10c (.node 0x20d .nil .nil) (.node 0x2f2 .nil .nil)) (.node 0x1a0
    (.node 0x292 .nil .nil) .nil)) (.node 0xca (.node 0x153 (.node 0x24d .nil .nil)
    (.node 0x333 .nil .nil)) (.node 0x1cf (.node 0x2b7 .nil .nil) .nil)))) (.node 0x26 (.node 0x42
    (.node 0x87 (.node 0xf7 (.node 0x1f9 .nil .nil) (.node 0x2d8 .nil .nil)) (.node 0x182
    (.node 0x284 .nil .nil) .nil)) (.node 0xb8 (.node 0x13e (.node 0x23d .nil .nil)
    (.node 0x326 .nil .nil)) (.node 0x1c2 (.node 0x2b0 .nil .nil) .nil))) (.node 0x64 (.node 0x9c
    (.node 0x117 (.node 0x21c .nil .nil) (.node 0x308 .nil .nil)) (.node 0x1b0
    (.node 0x29a .nil .nil) .nil)) (.node 0xd3 (.node 0x165 (.node 0x262 .nil .nil)
    (.node 0x341 .nil .nil)) (.node 0x1e0 (.node 0x2c9 .nil .nil) .nil)))))))
  firsts := (.node 0x0 (.node 0xc (.node 0x15 (.node 0x2a (.node 0x4d (.node 0xa5 .nil .nil) .nil)
    (.node 0x79 (.node 0xd5 .nil .nil) .nil)) (.node 0x3d (.node 0x61 (.node 0xbc .nil .nil) .nil)
    (.node 0x93 .nil .nil))) (.node 0x1c (.node 0x33 (.node 0x59 (.node 0xab .nil .nil) .nil)
    (.node 0x83 (.node 0xdb .nil .nil) .nil)) (.node 0x43 (.node 0x70 (.node 0xcc .nil .nil) .nil)
    (.node 0x9f .nil .nil)))) (.node 0xf (.node 0x18 (.node 0x2f (.node 0x53
    (.node 0xa8 .nil .nil) .nil) (.node 0x81 (.node 0xd8 .nil .nil) .nil)) (.node 0x42 (.node 0x6a
    (.node 0xc7 .nil .nil) .nil) (.node 0x9d .nil .nil))) (.node 0x24 (.node 0x3b (.node 0x5f
    (.node 0xb3 .nil .nil) .nil) (.node 0x88 (.node 0xde .nil .nil) .nil)) (.node 0x47 (.node 0x75
    (.node 0xd2 .nil .nil) .nil) (.node 0xa1 .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 1] (.node [2, 2, 1] (.node [2, 2, 1]
    (.node [2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 1, 1] (.node [2, 2, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 3, 1, 2, 1] (.node [2, 1, 0] .nil .nil) .nil)) (.node [2, 2, 2, 3, 1]
    (.node [2, 2, 2, 2, 2, 2, 1, 1, 1] (.node [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 0] .nil .nil) .nil)
    (.node [2, 2, 2, 1, 2, 2, 3, 3, 3, 1] .nil .nil))) (.node [2, 2, 2, 2, 2, 2, 2, 1]
    (.node [2, 2, 2, 2, 3, 1, 2, 1] (.node [2, 2, 1, 2, 3, 1]
    (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil) (.node [2, 2, 2, 3, 1]
    (.node [2, 2, 0] .nil .nil) .nil)) (.node [2, 2, 2, 1] (.node [2, 2, 2, 2, 1]
    (.node [2, 2, 3, 1, 2, 1] .nil .nil) .nil) (.node [4, 1] .nil .nil))))
    (.node [2, 2, 2, 2, 2, 1] (.node [2, 1, 3, 1] (.node [2, 2, 2, 1] (.node [2, 1, 2, 1, 3, 3]
    (.node [3, 4, 1] .nil .nil) .nil) (.node [2, 2] (.node [2, 2, 0] .nil .nil) .nil)) (.node [2]
    (.node [2, 2, 3, 1, 2, 1] (.node [2, 2, 1, 1, 1] .nil .nil) .nil) (.node [3, 1] .nil .nil)))
    (.node [2, 2, 3, 1, 2, 1] (.node [2, 2] (.node [3, 1]
    (.node [2, 2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
    (.node [2, 1, 0] .nil .nil) .nil)) (.node [2, 2, 3, 2, 2, 1] (.node [2, 2, 2, 1]
    (.node [2, 2, 1] .nil .nil) .nil) (.node [2, 2, 2, 0] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ff40fffa (.node 0x6dff81fe405ff0 (.node 0x6dff81fe405ff6 (.node 0x6dff81fe405fb2
    (.node 0x6dff81ff405ff7 (.node 0x6dff81ffc04ff7 .nil .nil) .nil) (.node 0x6dff81fe405ff7
    (.node 0x6dff81ff405ff2 .nil .nil) .nil)) (.node 0x6dff81fe405ff3 (.node 0x6dff81fe40dff2
    (.node 0x6dff81ffc05f33 .nil .nil) .nil) (.node 0x6dff81ffc05ff7 .nil .nil)))
    (.node 0x6dff81fe405fb2 (.node 0x6dff81fe405ff7 (.node 0x6dff81fcc0ffff
    (.node 0x6dff81ffc00fd7 .nil .nil) .nil) (.node 0x6dff81ff405ff3
    (.node 0x6dff81fe405fb6 .nil .nil) .nil)) (.node 0x6dff81ff405ff2 (.node 0x6dff81ff405ff2
    (.node 0x6dff81fe405ff7 .nil .nil) .nil) (.node 0x6dff81ffc04ff6 .nil .nil))))
    (.node 0x6dff81fe405ff0 (.node 0x6dff81fe405fb6 (.node 0x6dff81fe405ff3
    (.node 0x6dff81ff40ffff (.node 0x6dff81ffc04ff7 .nil .nil) .nil) (.node 0x6dff81ff405ff3
    (.node 0x6dff81ff405ff0 .nil .nil) .nil)) (.node 0x6dff81fe405ff2 (.node 0x6dff81ff40dff3
    (.node 0x6dff81fe405ff2 .nil .nil) .nil) (.node 0x6dff81ffc05ff7 .nil .nil)))
    (.node 0x6dff81ff405fb7 (.node 0x6dff81fe405ff7 (.node 0x6dff81ff40dff2
    (.node 0x6dff81ffc00ff6 .nil .nil) .nil) (.node 0x6dff81ff405ff2
    (.node 0x6dff81ff405ff6 .nil .nil) .nil)) (.node 0x6dff81ff405ff7 (.node 0x6dff81ff405ff5
    (.node 0x6dff81fe405ff6 .nil .nil) .nil) (.node 0x6dff81ffc04ff2 .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 222) (xorR32R32Effect (π.pc code 222) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 222) (fun s => s.RIP = (π.pc code 222)) (xorR32R32Effect (π.pc code 222) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 223) (ForAllInputs (DataStorePre (π.pc code 223) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 223) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 223) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 219) (xorR32R32Effect (π.pc code 219) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 219) (fun s => s.RIP = (π.pc code 219)) (xorR32R32Effect (π.pc code 219) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 220) (xorR32R32Effect (π.pc code 220) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 220) (fun s => s.RIP = (π.pc code 220)) (xorR32R32Effect (π.pc code 220) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 216) (xorR32R32Effect (π.pc code 216) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 216) (fun s => s.RIP = (π.pc code 216)) (xorR32R32Effect (π.pc code 216) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 217) (xorR32R32Effect (π.pc code 217) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 217) (fun s => s.RIP = (π.pc code 217)) (xorR32R32Effect (π.pc code 217) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 57), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 213) (leaR32Effect (π.pc code 213) 3 0 (.base 5 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 213) (fun s => s.RIP = (π.pc code 213)) (leaR32Effect (π.pc code 213) 3 0 (.base 5 (.d8 0xff))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 214) (ForAllInputs (DataStorePre (π.pc code 214) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 214) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 214) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 55), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 210) (movssXmmM32Effect (π.pc code 210) 5 1 (.base 14 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14] []) (.reg (.xmm 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 210) (ForAllInputs (DataLoadPre (π.pc code 210) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 210) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 210) 5 1 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 211) (cmpR32Imm8Effect (π.pc code 211) 3 5 0x1) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 211) (fun s => s.RIP = (π.pc code 211)) (cmpR32Imm8Effect (π.pc code 211) 3 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 42, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 57), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 39, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 57), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 204) (movssXmmM32Effect (π.pc code 204) 4 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 204) (ForAllInputs (DataLoadPre (π.pc code 204) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 204) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 204) 4 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 205) (addR64Imm8Effect (π.pc code 205) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 205) (fun s => s.RIP = (π.pc code 205)) (addR64Imm8Effect (π.pc code 205) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 206) (divssXmmM32Effect (π.pc code 206) 7 0 (.sib 12 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 12] []) (.reg (.mxcsr))) #v[55, 39, 12]
    (.letOp (n := 60) (.out (π.pc code 206) (divssXmmM32Effect (π.pc code 206) 7 0 (.sib 12 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 12] []) (.reg (.xmm 0))) #v[55, 39, 12]
    (.letOp (n := 61) (.exec (π.pc code 206) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 206) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x10)) s ((π.pc code 206) + BitVec.ofNat 64 7)) 4))) (divssXmmM32Effect (π.pc code 206) 7 0 (.sib 12 none 0 (.d8 0x10))) (Reg.operands [.xmm 0, .mxcsr, .gpr 12] [])) #v[55, 39, 12]
    (.letOp (n := 62) (.exec (π.pc code 207) (ForAllInputs (DataStorePre (π.pc code 207) (fun s => AddrMode.addr (.base 0 (.d8 0xfc)) s ((π.pc code 207) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 207) 5 0 (.base 0 (.d8 0xfc))) (Reg.operands [.xmm 0, .gpr 0] [])) #v[60, 57]
    (.letOp (n := 63) (.out (π.pc code 208) (cmpR64R64Effect (π.pc code 208) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[57, 2]
    (.letOp (n := 64) (.exec (π.pc code 208) (fun s => s.RIP = (π.pc code 208)) (cmpR64R64Effect (π.pc code 208) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 2]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 37, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 63), (22, 22), (23, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 38, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 63), (22, 22), (23, 60), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 199) (movR64R64Effect (π.pc code 199) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 199) (fun s => s.RIP = (π.pc code 199)) (movR64R64Effect (π.pc code 199) 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 200) (leaR64Effect (π.pc code 200) 2 (.sib 14 (some 1) 2 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14, .gpr 1] []) (.reg (.gpr 2))) #v[14, 1]
    (.letOp (n := 58) (.exec (π.pc code 200) (fun s => s.RIP = (π.pc code 200)) (leaR64Effect (π.pc code 200) 2 (.sib 14 (some 1) 2 .none)) (Reg.operands [.gpr 14, .gpr 1] [])) #v[14, 1]
    (.letOp (n := 59) (.exec (π.pc code 201) (fun s => s.RIP = (π.pc code 201)) (fun _ => nopEffect (π.pc code 201) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 202) (fun s => s.RIP = (π.pc code 202)) (fun _ => nopEffect (π.pc code 202) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 203) (fun s => s.RIP = (π.pc code 203)) (fun _ => nopEffect (π.pc code 203) 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 37, RegMap.args [(0, 55), (1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 188) (movR64M64Effect (π.pc code 188) 2 (.sib 12 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 188) (ForAllInputs (DataLoadPre (π.pc code 188) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 188) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 188) 2 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 189) (addR64Imm8Effect (π.pc code 189) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 189) (fun s => s.RIP = (π.pc code 189)) (addR64Imm8Effect (π.pc code 189) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 190) (movR32R32Effect (π.pc code 190) 2 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 60) (.exec (π.pc code 190) (fun s => s.RIP = (π.pc code 190)) (movR32R32Effect (π.pc code 190) 2 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 61) (.out (π.pc code 191) (movR64R64Effect (π.pc code 191) 7 14) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 191) (fun s => s.RIP = (π.pc code 191)) (movR64R64Effect (π.pc code 191) 7 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.out (π.pc code 192) (popR64Effect (π.pc code 192) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 64) (.out (π.pc code 192) (popR64Effect (π.pc code 192) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 65) (.exec (π.pc code 192) (ForAllInputs (DataPopPre (π.pc code 192))) (popR64Effect (π.pc code 192) 1 3) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 66) (.out (π.pc code 193) (popR64Effect (π.pc code 193) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 193) (popR64Effect (π.pc code 193) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 193) (ForAllInputs (DataPopPre (π.pc code 193))) (popR64Effect (π.pc code 193) 1 5) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 194) (popR64Effect (π.pc code 194) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 194) (popR64Effect (π.pc code 194) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 194) (ForAllInputs (DataPopPre (π.pc code 194))) (popR64Effect (π.pc code 194) 2 12) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 195) (popR64Effect (π.pc code 195) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 195) (popR64Effect (π.pc code 195) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 195) (ForAllInputs (DataPopPre (π.pc code 195))) (popR64Effect (π.pc code 195) 2 13) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 196) (popR64Effect (π.pc code 196) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[73]
    (.letOp (n := 76) (.out (π.pc code 196) (popR64Effect (π.pc code 196) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 196) (ForAllInputs (DataPopPre (π.pc code 196))) (popR64Effect (π.pc code 196) 2 14) (Reg.operands [.gpr 4] [])) #v[73]
    (.letOp (n := 78) (.out (π.pc code 197) (popR64Effect (π.pc code 197) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[76]
    (.letOp (n := 79) (.out (π.pc code 197) (popR64Effect (π.pc code 197) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[76]
    (.letOp (n := 80) (.exec (π.pc code 197) (ForAllInputs (DataPopPre (π.pc code 197))) (popR64Effect (π.pc code 197) 2 15) (Reg.operands [.gpr 4] [])) #v[76]
    (.terminate (.br ⟨.fn "sample_topp", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 63), (4, 79), (5, 66), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 69), (13, 72), (14, 75), (15, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 179) (addR64Imm8Effect (π.pc code 179) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 179) (fun s => s.RIP = (π.pc code 179)) (addR64Imm8Effect (π.pc code 179) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 180) (leaR32Effect (π.pc code 180) 3 0 (.base 5 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (leaR32Effect (π.pc code 180) 3 0 (.base 5 (.d8 0xff))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 181) (popR64Effect (π.pc code 181) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 181) (popR64Effect (π.pc code 181) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 181) (ForAllInputs (DataPopPre (π.pc code 181))) (popR64Effect (π.pc code 181) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 182) (popR64Effect (π.pc code 182) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 182) (popR64Effect (π.pc code 182) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 182) (ForAllInputs (DataPopPre (π.pc code 182))) (popR64Effect (π.pc code 182) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 183) (popR64Effect (π.pc code 183) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 183) (popR64Effect (π.pc code 183) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 183) (ForAllInputs (DataPopPre (π.pc code 183))) (popR64Effect (π.pc code 183) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 184) (popR64Effect (π.pc code 184) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 184) (popR64Effect (π.pc code 184) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 184) (ForAllInputs (DataPopPre (π.pc code 184))) (popR64Effect (π.pc code 184) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 185) (popR64Effect (π.pc code 185) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 185) (popR64Effect (π.pc code 185) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 185) (ForAllInputs (DataPopPre (π.pc code 185))) (popR64Effect (π.pc code 185) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 186) (popR64Effect (π.pc code 186) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 186) (popR64Effect (π.pc code 186) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 186) (ForAllInputs (DataPopPre (π.pc code 186))) (popR64Effect (π.pc code 186) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.letOp (n := 77) (.out (π.pc code 187) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[75]
    (.letOp (n := 78) (.out (π.pc code 187) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 187) (ForAllInputs (DataRetPre (π.pc code 187))) (retEffect) (Reg.operands [.gpr 4] [])) #v[75]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 78), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80) (some ⟨77, by decide⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 171) (addR64Imm8Effect (π.pc code 171) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 171) (fun s => s.RIP = (π.pc code 171)) (addR64Imm8Effect (π.pc code 171) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 172) (popR64Effect (π.pc code 172) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 172) (popR64Effect (π.pc code 172) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 172) (ForAllInputs (DataPopPre (π.pc code 172))) (popR64Effect (π.pc code 172) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 173) (popR64Effect (π.pc code 173) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 173) (popR64Effect (π.pc code 173) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 173) (ForAllInputs (DataPopPre (π.pc code 173))) (popR64Effect (π.pc code 173) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 174) (popR64Effect (π.pc code 174) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 174) (popR64Effect (π.pc code 174) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 174) (ForAllInputs (DataPopPre (π.pc code 174))) (popR64Effect (π.pc code 174) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 175) (popR64Effect (π.pc code 175) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 175) (popR64Effect (π.pc code 175) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 175) (ForAllInputs (DataPopPre (π.pc code 175))) (popR64Effect (π.pc code 175) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 176) (popR64Effect (π.pc code 176) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 176) (popR64Effect (π.pc code 176) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 176) (ForAllInputs (DataPopPre (π.pc code 176))) (popR64Effect (π.pc code 176) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 177) (popR64Effect (π.pc code 177) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 177) (popR64Effect (π.pc code 177) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 177) (ForAllInputs (DataPopPre (π.pc code 177))) (popR64Effect (π.pc code 177) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 178) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 178) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 178) (ForAllInputs (DataRetPre (π.pc code 178))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 168) (addssXmmM32Effect (π.pc code 168) 6 0 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 14, .gpr 0] []) (.reg (.mxcsr))) #v[23, 39, 14, 0]
    (.letOp (n := 56) (.out (π.pc code 168) (addssXmmM32Effect (π.pc code 168) 6 0 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 14, .gpr 0] []) (.reg (.xmm 0))) #v[23, 39, 14, 0]
    (.letOp (n := 57) (.exec (π.pc code 168) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 168) (fun s => AddrMode.addr (.sib 14 (some 0) 2 .none) s ((π.pc code 168) + BitVec.ofNat 64 6)) 4))) (addssXmmM32Effect (π.pc code 168) 6 0 (.sib 14 (some 0) 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 14, .gpr 0] [])) #v[23, 39, 14, 0]
    (.letOp (n := 58) (.out (π.pc code 169) (comissXmmXmmEffect (π.pc code 169) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[56, 24, 55]
    (.letOp (n := 59) (.out (π.pc code 169) (comissXmmXmmEffect (π.pc code 169) 3 0 1) (EffectPart.reads (.flag .CF) [.xmm 0, .xmm 1, .mxcsr] []) (.flag .CF)) #v[56, 24, 55]
    (.letOp (n := 60) (.out (π.pc code 169) (comissXmmXmmEffect (π.pc code 169) 3 0 1) (EffectPart.reads (.flag .ZF) [.xmm 0, .xmm 1, .mxcsr] []) (.flag .ZF)) #v[56, 24, 55]
    (.letOp (n := 61) (.exec (π.pc code 169) (FpMasked (fun s => s.RIP = (π.pc code 169))) (comissXmmXmmEffect (π.pc code 169) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[56, 24, 55]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (16, 59), (19, 60), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 33, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (16, 59), (19, 60), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 165) (addR64Imm8Effect (π.pc code 165) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (addR64Imm8Effect (π.pc code 165) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 166) (cmpR64R64Effect (π.pc code 166) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 55]
    (.letOp (n := 58) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (cmpR64R64Effect (π.pc code 166) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 34, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 32, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 161) (movsxdR64R32Effect (π.pc code 161) 3 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (movsxdR64R32Effect (π.pc code 161) 3 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 162) (xorR32R32Effect (π.pc code 162) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 162) (fun s => s.RIP = (π.pc code 162)) (xorR32R32Effect (π.pc code 162) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 163) (pxorXmmXmmEffect (π.pc code 163) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 60) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (pxorXmmXmmEffect (π.pc code 163) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 57), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 159) (testR32R32Effect (π.pc code 159) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.out (π.pc code 159) (testR32R32Effect (π.pc code 159) 2 5 5) (EffectPart.reads (.flag .SF) [.gpr 5, .gpr 5] []) (.flag .SF)) #v[5, 5]
    (.letOp (n := 57) (.out (π.pc code 159) (testR32R32Effect (π.pc code 159) 2 5 5) (EffectPart.reads (.flag .OF) [.gpr 5, .gpr 5] []) (.flag .OF)) #v[5, 5]
    (.letOp (n := 58) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (testR32R32Effect (π.pc code 159) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 34, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 30, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 157) (comissXmmM32Effect (π.pc code 157) 7 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 157) (comissXmmM32Effect (π.pc code 157) 7 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.flag .CF) [.xmm 0, .mxcsr] []) (.flag .CF)) #v[23, 39]
    (.letOp (n := 57) (.exec (π.pc code 157) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 157) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 157) + BitVec.ofNat 64 7)) 4))) (comissXmmM32Effect (π.pc code 157) 7 0 (.rip (π.rel32 code 4))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.letOp (n := 58) (.pure (condOp 2)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (16, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (16, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 147) (shrR64Effect (π.pc code 147) 4 0 27) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (shrR64Effect (π.pc code 147) 4 0 27) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 148) (xorR64R64Effect (π.pc code 148) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[55, 2]
    (.letOp (n := 58) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (xorR64R64Effect (π.pc code 148) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 59) (.out (π.pc code 149) (movR64Imm64Effect (π.pc code 149) 2 0x2545f4914f6cdd1d) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (movR64Imm64Effect (π.pc code 149) 2 0x2545f4914f6cdd1d) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 150) (ForAllInputs (DataStorePre (π.pc code 150) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x18)) s ((π.pc code 150) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 150) 0 (.sib 12 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 12] [])) #v[57, 12]
    (.letOp (n := 62) (.out (π.pc code 151) (imulR64R64Effect (π.pc code 151) 4 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 59]
    (.letOp (n := 63) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (imulR64R64Effect (π.pc code 151) 4 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 59]
    (.letOp (n := 64) (.out (π.pc code 152) (shrR64Effect (π.pc code 152) 4 0 40) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (shrR64Effect (π.pc code 152) 4 0 40) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[62]
    (.letOp (n := 66) (.out (π.pc code 153) (comissXmmXmmEffect (π.pc code 153) 3 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[25, 23, 39]
    (.letOp (n := 67) (.out (π.pc code 153) (comissXmmXmmEffect (π.pc code 153) 3 2 0) (EffectPart.reads (.flag .CF) [.xmm 2, .xmm 0, .mxcsr] []) (.flag .CF)) #v[25, 23, 39]
    (.letOp (n := 68) (.exec (π.pc code 153) (FpMasked (fun s => s.RIP = (π.pc code 153))) (comissXmmXmmEffect (π.pc code 153) 3 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[25, 23, 39]
    (.letOp (n := 69) (.out (π.pc code 154) (cvtsi2ssXmmR32Effect (π.pc code 154) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .gpr 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 64, 66]
    (.letOp (n := 70) (.out (π.pc code 154) (cvtsi2ssXmmR32Effect (π.pc code 154) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .gpr 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 64, 66]
    (.letOp (n := 71) (.exec (π.pc code 154) (FpMasked (fun s => s.RIP = (π.pc code 154))) (cvtsi2ssXmmR32Effect (π.pc code 154) 4 1 0) (Reg.operands [.xmm 1, .gpr 0, .mxcsr] [])) #v[24, 64, 66]
    (.letOp (n := 72) (.out (π.pc code 155) (mulssXmmM32Effect (π.pc code 155) 8 1 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[70, 69]
    (.letOp (n := 73) (.out (π.pc code 155) (mulssXmmM32Effect (π.pc code 155) 8 1 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[70, 69]
    (.letOp (n := 74) (.exec (π.pc code 155) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 155) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 155) + BitVec.ofNat 64 8)) 4))) (mulssXmmM32Effect (π.pc code 155) 8 1 (.rip (π.rel32 code 3))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[70, 69]
    (.letOp (n := 75) (.pure (condOp 3)) #v[67]
    (.terminate (.condBr (Fin.last 75) ⟨.local 29, RegMap.args [(0, 64), (1, 1), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (16, 67), (22, 22), (23, 23), (24, 73), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩ ⟨.local 28, RegMap.args [(0, 64), (1, 1), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (16, 67), (22, 22), (23, 23), (24, 73), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 136) (movR64M64Effect (π.pc code 136) 2 (.sib 12 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 136) (ForAllInputs (DataLoadPre (π.pc code 136) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x18)) s ((π.pc code 136) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 136) 2 (.sib 12 none 0 (.d8 0x18))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 137) (movssXmmM32Effect (π.pc code 137) 7 0 (.sib 12 none 0 (.d8 0x14))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 12] []) (.reg (.xmm 0))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 137) (ForAllInputs (DataLoadPre (π.pc code 137) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x14)) s ((π.pc code 137) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 137) 7 0 (.sib 12 none 0 (.d8 0x14))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 138) (pxorXmmXmmEffect (π.pc code 138) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 60) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (pxorXmmXmmEffect (π.pc code 138) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 61) (.out (π.pc code 139) (pxorXmmXmmEffect (π.pc code 139) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 62) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (pxorXmmXmmEffect (π.pc code 139) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 63) (.out (π.pc code 140) (movR64R64Effect (π.pc code 140) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (movR64R64Effect (π.pc code 140) 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 141) (shrR64Effect (π.pc code 141) 4 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (shrR64Effect (π.pc code 141) 4 0 12) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 142) (xorR64R64Effect (π.pc code 142) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[65, 55]
    (.letOp (n := 68) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (xorR64R64Effect (π.pc code 142) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[65, 55]
    (.letOp (n := 69) (.out (π.pc code 143) (movR64R64Effect (π.pc code 143) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (movR64R64Effect (π.pc code 143) 2 0) (Reg.operands [.gpr 0] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 144) (shlR64Effect (π.pc code 144) 4 2 25) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (shlR64Effect (π.pc code 144) 4 2 25) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 145) (xorR64R64Effect (π.pc code 145) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[71, 67]
    (.letOp (n := 74) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (xorR64R64Effect (π.pc code 145) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[71, 67]
    (.letOp (n := 75) (.out (π.pc code 146) (movR64R64Effect (π.pc code 146) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (movR64R64Effect (π.pc code 146) 0 2) (Reg.operands [.gpr 2] [])) #v[73]
    (.terminate (.br ⟨.local 27, RegMap.args [(0, 75), (1, 1), (2, 73), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (23, 57), (24, 61), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 131) (cdqeEffect (π.pc code 131) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (cdqeEffect (π.pc code 131) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 132) (leaR64Effect (π.pc code 132) 0 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14, .gpr 0] []) (.reg (.gpr 0))) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (leaR64Effect (π.pc code 132) 0 (.sib 14 (some 0) 2 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 55]
    (.letOp (n := 59) (.out (π.pc code 133) (movssXmmM32Effect (π.pc code 133) 4 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 133) (ForAllInputs (DataLoadPre (π.pc code 133) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 133) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 133) 4 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 134) (divssXmmXmmEffect (π.pc code 134) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[59, 25, 39]
    (.letOp (n := 62) (.out (π.pc code 134) (divssXmmXmmEffect (π.pc code 134) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[59, 25, 39]
    (.letOp (n := 63) (.exec (π.pc code 134) (FpMasked (fun s => s.RIP = (π.pc code 134))) (divssXmmXmmEffect (π.pc code 134) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[59, 25, 39]
    (.letOp (n := 64) (.exec (π.pc code 135) (ForAllInputs (DataStorePre (π.pc code 135) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 135) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 135) 4 0 (.base 0 .none)) (Reg.operands [.xmm 0, .gpr 0] [])) #v[62, 57]
    (.terminate (.br ⟨.local 26, RegMap.args [(0, 57), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 129) (andR32Imm8Effect (π.pc code 129) 3 1 0xfe) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (andR32Imm8Effect (π.pc code 129) 3 1 0xfe) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 130) (addR32R32Effect (π.pc code 130) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (addR32R32Effect (π.pc code 130) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 55]
    (.terminate (.br ⟨.local 25, RegMap.args [(0, 57), (1, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 121) (movqXmmM64Effect (π.pc code 121) 6 0 (.sib 14 (some 2) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 2] []) (.reg (.xmm 0))) #v[14, 2]
    (.letOp (n := 56) (.exec (π.pc code 121) (ForAllInputs (DataLoadPre (π.pc code 121) (fun s => AddrMode.addr (.sib 14 (some 2) 2 .none) s ((π.pc code 121) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 121) 6 0 (.sib 14 (some 2) 2 .none)) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 2]
    (.letOp (n := 57) (.out (π.pc code 122) (movapsXmmXmmEffect (π.pc code 122) 3 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 2] []) (.reg (.xmm 1))) #v[25]
    (.letOp (n := 58) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (movapsXmmXmmEffect (π.pc code 122) 3 1 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 59) (.out (π.pc code 123) (shufpsXmmXmmImm8Effect (π.pc code 123) 4 1 1 0xe0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[57, 57]
    (.letOp (n := 60) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (shufpsXmmXmmImm8Effect (π.pc code 123) 4 1 1 0xe0) (Reg.operands [.xmm 1, .xmm 1] [])) #v[57, 57]
    (.letOp (n := 61) (.out (π.pc code 124) (movhpsXmmM64Effect (π.pc code 124) 7 1 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 124) (ForAllInputs (DataLoadPre (π.pc code 124) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 124) + BitVec.ofNat 64 7)) 8)) (movhpsXmmM64Effect (π.pc code 124) 7 1 (.rip (π.rel32 code 2))) (Reg.operands [.xmm 1] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 125) (divpsXmmXmmEffect (π.pc code 125) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 61, 39]
    (.letOp (n := 64) (.out (π.pc code 125) (divpsXmmXmmEffect (π.pc code 125) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 61, 39]
    (.letOp (n := 65) (.exec (π.pc code 125) (FpMasked (fun s => s.RIP = (π.pc code 125))) (divpsXmmXmmEffect (π.pc code 125) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 61, 39]
    (.letOp (n := 66) (.exec (π.pc code 126) (ForAllInputs (DataStorePre (π.pc code 126) (fun s => AddrMode.addr (.sib 14 (some 2) 2 .none) s ((π.pc code 126) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 126) 5 0 (.sib 14 (some 2) 2 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 2] [])) #v[64, 14, 2]
    (.letOp (n := 67) (.out (π.pc code 127) (testR8Imm8LowEffect (π.pc code 127) 1 0x1) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 68) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (testR8Imm8LowEffect (π.pc code 127) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 69) (.pure (condOp 4)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 67), (22, 22), (23, 64), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 67), (22, 22), (23, 64), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 117) (movR32R32Effect (π.pc code 117) 2 1 5) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (movR32R32Effect (π.pc code 117) 2 1 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 118) (subR32R32Effect (π.pc code 118) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 2] []) (.reg (.gpr 1))) #v[55, 2]
    (.letOp (n := 58) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (subR32R32Effect (π.pc code 118) 2 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[55, 2]
    (.letOp (n := 59) (.out (π.pc code 119) (cmpR32Imm8Effect (π.pc code 119) 3 1 0x1) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (cmpR32Imm8Effect (π.pc code 119) 3 1 0x1) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 25, RegMap.args [(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 57), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 59), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 112) (movR32R32Effect (π.pc code 112) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (movR32R32Effect (π.pc code 112) 2 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 113) (andR32Imm8Effect (π.pc code 113) 3 0 0xfc) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (andR32Imm8Effect (π.pc code 113) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 114) (movR32R32Effect (π.pc code 114) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (movR32R32Effect (π.pc code 114) 2 2 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 115) (cmpR32R32Effect (π.pc code 115) 2 0 5) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 5] []) (.flag .ZF)) #v[57, 5]
    (.letOp (n := 62) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (cmpR32R32Effect (π.pc code 115) 2 0 5) (Reg.operands [.gpr 0, .gpr 5] [])) #v[57, 5]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 26, RegMap.args [(0, 57), (1, 1), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 22, RegMap.args [(0, 57), (1, 1), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 61), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (movupsXmmM128Effect (π.pc code 106) 4 0 (.base 15 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 15] []) (.reg (.xmm 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 106) (ForAllInputs (DataLoadPre (π.pc code 106) (fun s => AddrMode.addr (.base 15 .none) s ((π.pc code 106) + BitVec.ofNat 64 4)) 16)) (movupsXmmM128Effect (π.pc code 106) 4 0 (.base 15 .none)) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 107) (addR64Imm8Effect (π.pc code 107) 15 0x10) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (addR64Imm8Effect (π.pc code 107) 15 0x10) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 108) (divpsXmmXmmEffect (π.pc code 108) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 108) (divpsXmmXmmEffect (π.pc code 108) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 108) (FpMasked (fun s => s.RIP = (π.pc code 108))) (divpsXmmXmmEffect (π.pc code 108) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 62) (.exec (π.pc code 109) (ForAllInputs (DataStorePre (π.pc code 109) (fun s => AddrMode.addr (.base 15 (.d8 0xf0)) s ((π.pc code 109) + BitVec.ofNat 64 5)) 16)) (movupsM128XmmEffect (π.pc code 109) 5 0 (.base 15 (.d8 0xf0))) (Reg.operands [.xmm 0, .gpr 15] [])) #v[60, 57]
    (.letOp (n := 63) (.out (π.pc code 110) (cmpR64R64Effect (π.pc code 110) 15 0) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 0] []) (.flag .ZF)) #v[57, 0]
    (.letOp (n := 64) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (cmpR64R64Effect (π.pc code 110) 15 0) (Reg.operands [.gpr 15, .gpr 0] [])) #v[57, 0]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 57), (19, 63), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 57), (19, 63), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 97) (movR32R32Effect (π.pc code 97) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (movR32R32Effect (π.pc code 97) 2 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 98) (movapsXmmXmmEffect (π.pc code 98) 3 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 2] []) (.reg (.xmm 1))) #v[25]
    (.letOp (n := 58) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (movapsXmmXmmEffect (π.pc code 98) 3 1 2) (Reg.operands [.xmm 2] [])) #v[25]
    (.letOp (n := 59) (.out (π.pc code 99) (shrR32Effect (π.pc code 99) 3 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (shrR32Effect (π.pc code 99) 3 0 2) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 100) (shufpsXmmXmmImm8Effect (π.pc code 100) 4 1 1 0x0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (shufpsXmmXmmImm8Effect (π.pc code 100) 4 1 1 0x0) (Reg.operands [.xmm 1, .xmm 1] [])) #v[57, 57]
    (.letOp (n := 63) (.out (π.pc code 101) (shlR64Effect (π.pc code 101) 4 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (shlR64Effect (π.pc code 101) 4 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 102) (addR64R64Effect (π.pc code 102) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 14] []) (.reg (.gpr 0))) #v[63, 14]
    (.letOp (n := 66) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (addR64R64Effect (π.pc code 102) 0 14) (Reg.operands [.gpr 0, .gpr 14] [])) #v[63, 14]
    (.letOp (n := 67) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (fun _ => nopEffect (π.pc code 103) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (fun _ => nopEffect (π.pc code 104) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (fun _ => nopEffect (π.pc code 105) 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 65), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (22, 22), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (cmpMImm8Effect (π.pc code 95) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x2) (EffectPart.reads (.flag .CF) [.gpr 4] []) (.flag .CF)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 95) (cmpMImm8Effect (π.pc code 95) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 95) (ForAllInputs (DataLoadPre (π.pc code 95) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 95) + BitVec.ofNat 64 5)) 4)) (cmpMImm8Effect (π.pc code 95) 5 32 (.sib 4 none 0 (.d8 0xc)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 40, RegMap.args [(1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 19, RegMap.args [(1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (movssXmmM32Effect (π.pc code 89) 6 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 2)) [.gpr 4] []) (.reg (.xmm 2))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 89) (ForAllInputs (DataLoadPre (π.pc code 89) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 89) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 89) 6 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 90) (movssXmmM32Effect (π.pc code 90) 6 1 (.sib 4 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 90) (ForAllInputs (DataLoadPre (π.pc code 90) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 90) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 90) 6 1 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 91) (ForAllInputs (DataStorePre (π.pc code 91) (fun s => AddrMode.addr (.base 3 (.d8 0xfc)) s ((π.pc code 91) + BitVec.ofNat 64 5)) 4)) (movssM32XmmEffect (π.pc code 91) 5 0 (.base 3 (.d8 0xfc))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.letOp (n := 60) (.out (π.pc code 92) (cmpR64R64Effect (π.pc code 92) 13 3) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 3] []) (.flag .ZF)) #v[13, 3]
    (.letOp (n := 61) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (cmpR64R64Effect (π.pc code 92) 13 3) (Reg.operands [.gpr 13, .gpr 3] [])) #v[13, 3]
    (.letOp (n := 62) (.out (π.pc code 93) (addssXmmXmmEffect (π.pc code 93) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 63) (.out (π.pc code 93) (addssXmmXmmEffect (π.pc code 93) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[55, 23, 39]
    (.letOp (n := 64) (.exec (π.pc code 93) (FpMasked (fun s => s.RIP = (π.pc code 93))) (addssXmmXmmEffect (π.pc code 93) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 65) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 65) ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 57), (25, 63), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 23), (24, 57), (25, 63), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 62), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (movssXmmM32Effect (π.pc code 83) 4 0 (.base 3 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 3] []) (.reg (.xmm 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 83) (ForAllInputs (DataLoadPre (π.pc code 83) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 83) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 83) 4 0 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 84) (ForAllInputs (DataStorePre (π.pc code 84) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 84) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 84) 6 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 2, .gpr 4] [])) #v[25, 4]
    (.letOp (n := 58) (.out (π.pc code 85) (addR64Imm8Effect (π.pc code 85) 3 0x4) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 59) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (addR64Imm8Effect (π.pc code 85) 3 0x4) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 86) (ForAllInputs (DataStorePre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x4)) s ((π.pc code 86) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 86) 6 1 (.sib 4 none 0 (.d8 0x4))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[24, 4]
    (.letOp (n := 61) (.out (π.pc code 87) (subssXmmXmmEffect (π.pc code 87) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 62) (.out (π.pc code 87) (subssXmmXmmEffect (π.pc code 87) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 24, 39]
    (.letOp (n := 63) (.exec (π.pc code 87) (FpMasked (fun s => s.RIP = (π.pc code 87))) (subssXmmXmmEffect (π.pc code 87) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 64) (.out (π.pc code 88) (callEffect (fun _ => (π.sym "expf")) (π.pc code 89)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 88) (ForAllInputs (DataPushPre (π.pc code 88))) (callEffect (fun _ => (π.sym "expf")) (π.pc code 89)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.const ⟨64, π.pc code 89⟩) #v[]
    (.terminate (.call ⟨.fn "expf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 58), (4, 64), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 62), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 66) })))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (movR64R64Effect (π.pc code 77) 15 14) (EffectPart.reads (.reg (.gpr 15)) [.gpr 14] []) (.reg (.gpr 15))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movR64R64Effect (π.pc code 77) 15 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 78) (leaR64Effect (π.pc code 78) 13 (.sib 14 (some 1) 2 .none)) (EffectPart.reads (.reg (.gpr 13)) [.gpr 14, .gpr 1] []) (.reg (.gpr 13))) #v[14, 1]
    (.letOp (n := 58) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (leaR64Effect (π.pc code 78) 13 (.sib 14 (some 1) 2 .none)) (Reg.operands [.gpr 14, .gpr 1] [])) #v[14, 1]
    (.letOp (n := 59) (.out (π.pc code 79) (pxorXmmXmmEffect (π.pc code 79) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 60) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (pxorXmmXmmEffect (π.pc code 79) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 61) (.out (π.pc code 80) (movR64R64Effect (π.pc code 80) 3 14) (EffectPart.reads (.reg (.gpr 3)) [.gpr 14] []) (.reg (.gpr 3))) #v[14]
    (.letOp (n := 62) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (movR64R64Effect (π.pc code 80) 3 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 63) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (fun _ => nopEffect (π.pc code 81) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (fun _ => nopEffect (π.pc code 82) 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 61), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 55), (22, 22), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 71) (movssXmmM32Effect (π.pc code 71) 4 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 71) (ForAllInputs (DataLoadPre (π.pc code 71) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 71) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 71) 4 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 72) (addR64Imm8Effect (π.pc code 72) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (addR64Imm8Effect (π.pc code 72) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 73) (maxssXmmXmmEffect (π.pc code 73) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 73) (maxssXmmXmmEffect (π.pc code 73) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 73) (FpMasked (fun s => s.RIP = (π.pc code 73))) (maxssXmmXmmEffect (π.pc code 73) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 62) (.out (π.pc code 74) (movapsXmmXmmEffect (π.pc code 74) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movapsXmmXmmEffect (π.pc code 74) 3 1 0) (Reg.operands [.xmm 0] [])) #v[60]
    (.letOp (n := 64) (.out (π.pc code 75) (cmpR64R64Effect (π.pc code 75) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 57]
    (.letOp (n := 65) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (cmpR64R64Effect (π.pc code 75) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 57]
    (.letOp (n := 66) (.pure (condOp 5)) #v[64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 14, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 64), (22, 22), (23, 60), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 15, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 64), (22, 22), (23, 60), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (leaR32Effect (π.pc code 67) 3 2 (.base 5 (.d8 0xfe))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (leaR32Effect (π.pc code 67) 3 2 (.base 5 (.d8 0xfe))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 68) (leaR64Effect (π.pc code 68) 0 (.base 14 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (leaR64Effect (π.pc code 68) 0 (.base 14 (.d8 0x4))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 69) (leaR64Effect (π.pc code 69) 2 (.sib 14 (some 2) 2 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14, .gpr 2] []) (.reg (.gpr 2))) #v[14, 55]
    (.letOp (n := 60) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (leaR64Effect (π.pc code 69) 2 (.sib 14 (some 2) 2 (.d8 0x8))) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 55]
    (.letOp (n := 61) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (fun _ => nopEffect (π.pc code 70) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 57), (1, 1), (2, 59), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (movssXmmM32Effect (π.pc code 66) 5 1 (.base 14 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 14] []) (.reg (.xmm 1))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 66) (ForAllInputs (DataLoadPre (π.pc code 66) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 66) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 66) 5 1 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.terminate (.br ⟨.local 13, RegMap.args [(1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (cdqeEffect (π.pc code 61) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (cdqeEffect (π.pc code 61) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 62) (leaR64Effect (π.pc code 62) 0 (.sib 14 (some 0) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14, .gpr 0] []) (.reg (.gpr 0))) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (leaR64Effect (π.pc code 62) 0 (.sib 14 (some 0) 2 .none)) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 55]
    (.letOp (n := 59) (.out (π.pc code 63) (movssXmmM32Effect (π.pc code 63) 4 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 63) (ForAllInputs (DataLoadPre (π.pc code 63) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 63) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 63) 4 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 64) (divssXmmM32Effect (π.pc code 64) 7 0 (.sib 12 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 12] []) (.reg (.mxcsr))) #v[59, 39, 12]
    (.letOp (n := 62) (.out (π.pc code 64) (divssXmmM32Effect (π.pc code 64) 7 0 (.sib 12 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 12] []) (.reg (.xmm 0))) #v[59, 39, 12]
    (.letOp (n := 63) (.exec (π.pc code 64) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 64) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x10)) s ((π.pc code 64) + BitVec.ofNat 64 7)) 4))) (divssXmmM32Effect (π.pc code 64) 7 0 (.sib 12 none 0 (.d8 0x10))) (Reg.operands [.xmm 0, .mxcsr, .gpr 12] [])) #v[59, 39, 12]
    (.letOp (n := 64) (.exec (π.pc code 65) (ForAllInputs (DataStorePre (π.pc code 65) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 65) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 65) 4 0 (.base 0 .none)) (Reg.operands [.xmm 0, .gpr 0] [])) #v[62, 57]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 57), (1, 1), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (23, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (andR32Imm8Effect (π.pc code 59) 3 2 0xfe) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (andR32Imm8Effect (π.pc code 59) 3 2 0xfe) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 60) (addR32R32Effect (π.pc code 60) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (addR32R32Effect (π.pc code 60) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 55]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 57), (1, 1), (2, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (movssXmmM32Effect (π.pc code 51) 7 1 (.sib 12 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 12] []) (.reg (.xmm 1))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 51) (ForAllInputs (DataLoadPre (π.pc code 51) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x10)) s ((π.pc code 51) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 51) 7 1 (.sib 12 none 0 (.d8 0x10))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 52) (movqXmmM64Effect (π.pc code 52) 6 0 (.sib 14 (some 6) 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 14, .gpr 6] []) (.reg (.xmm 0))) #v[14, 6]
    (.letOp (n := 58) (.exec (π.pc code 52) (ForAllInputs (DataLoadPre (π.pc code 52) (fun s => AddrMode.addr (.sib 14 (some 6) 2 .none) s ((π.pc code 52) + BitVec.ofNat 64 6)) 8)) (movqXmmM64Effect (π.pc code 52) 6 0 (.sib 14 (some 6) 2 .none)) (Reg.operands [.gpr 14, .gpr 6] [])) #v[14, 6]
    (.letOp (n := 59) (.out (π.pc code 53) (shufpsXmmXmmImm8Effect (π.pc code 53) 4 1 1 0xe0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (shufpsXmmXmmImm8Effect (π.pc code 53) 4 1 1 0xe0) (Reg.operands [.xmm 1, .xmm 1] [])) #v[55, 55]
    (.letOp (n := 61) (.out (π.pc code 54) (movhpsXmmM64Effect (π.pc code 54) 7 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 54) (ForAllInputs (DataLoadPre (π.pc code 54) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 54) + BitVec.ofNat 64 7)) 8)) (movhpsXmmM64Effect (π.pc code 54) 7 1 (.rip (π.rel32 code 0))) (Reg.operands [.xmm 1] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 55) (divpsXmmXmmEffect (π.pc code 55) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[57, 61, 39]
    (.letOp (n := 64) (.out (π.pc code 55) (divpsXmmXmmEffect (π.pc code 55) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[57, 61, 39]
    (.letOp (n := 65) (.exec (π.pc code 55) (FpMasked (fun s => s.RIP = (π.pc code 55))) (divpsXmmXmmEffect (π.pc code 55) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[57, 61, 39]
    (.letOp (n := 66) (.exec (π.pc code 56) (ForAllInputs (DataStorePre (π.pc code 56) (fun s => AddrMode.addr (.sib 14 (some 6) 2 .none) s ((π.pc code 56) + BitVec.ofNat 64 5)) 8)) (movlpsM64XmmEffect (π.pc code 56) 5 0 (.sib 14 (some 6) 2 .none)) (Reg.operands [.xmm 0, .gpr 14, .gpr 6] [])) #v[64, 14, 6]
    (.letOp (n := 67) (.out (π.pc code 57) (testR8Imm8LowEffect (π.pc code 57) 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 68) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (testR8Imm8LowEffect (π.pc code 57) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 69) (.pure (condOp 4)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 67), (22, 22), (23, 64), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 67), (22, 22), (23, 64), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 63), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (movR32R32Effect (π.pc code 47) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR32R32Effect (π.pc code 47) 2 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 48) (subR32R32Effect (π.pc code 48) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (subR32R32Effect (π.pc code 48) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 49) (cmpR32Imm8Effect (π.pc code 49) 3 2 0x1) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (cmpR32Imm8Effect (π.pc code 49) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 59), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 59), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (movR32R32Effect (π.pc code 42) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR32R32Effect (π.pc code 42) 2 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 43) (andR32Imm8Effect (π.pc code 43) 3 0 0xfc) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (andR32Imm8Effect (π.pc code 43) 3 0 0xfc) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 44) (movR32R32Effect (π.pc code 44) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR32R32Effect (π.pc code 44) 2 6 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 45) (cmpR32R32Effect (π.pc code 45) 2 5 0) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 0] []) (.flag .ZF)) #v[5, 57]
    (.letOp (n := 62) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (cmpR32R32Effect (π.pc code 45) 2 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 57]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 12, RegMap.args [(0, 57), (1, 1), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 61), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 8, RegMap.args [(0, 57), (1, 1), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 61), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (movupsXmmM128Effect (π.pc code 36) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 0] []) (.reg (.xmm 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 36) (ForAllInputs (DataLoadPre (π.pc code 36) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 36) + BitVec.ofNat 64 3)) 16)) (movupsXmmM128Effect (π.pc code 36) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 37) (addR64Imm8Effect (π.pc code 37) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (addR64Imm8Effect (π.pc code 37) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 38) (divpsXmmXmmEffect (π.pc code 38) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 38) (divpsXmmXmmEffect (π.pc code 38) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[55, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 38) (FpMasked (fun s => s.RIP = (π.pc code 38))) (divpsXmmXmmEffect (π.pc code 38) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 62) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.base 0 (.d8 0xf0)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 39) 4 0 (.base 0 (.d8 0xf0))) (Reg.operands [.xmm 0, .gpr 0] [])) #v[60, 57]
    (.letOp (n := 63) (.out (π.pc code 40) (cmpR64R64Effect (π.pc code 40) 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 57]
    (.letOp (n := 64) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (cmpR64R64Effect (π.pc code 40) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 57]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 6, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 63), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 7, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 63), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR32R32Effect (π.pc code 28) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR32R32Effect (π.pc code 28) 2 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 29) (movssXmmM32Effect (π.pc code 29) 7 1 (.sib 12 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 12] []) (.reg (.xmm 1))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 29) (ForAllInputs (DataLoadPre (π.pc code 29) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x10)) s ((π.pc code 29) + BitVec.ofNat 64 7)) 4)) (movssXmmM32Effect (π.pc code 29) 7 1 (.sib 12 none 0 (.d8 0x10))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 30) (movR64R64Effect (π.pc code 30) 0 14) (EffectPart.reads (.reg (.gpr 0)) [.gpr 14] []) (.reg (.gpr 0))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR64R64Effect (π.pc code 30) 0 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 31) (shrR32Effect (π.pc code 31) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (shrR32Effect (π.pc code 31) 3 2 2) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 32) (shlR64Effect (π.pc code 32) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (shlR64Effect (π.pc code 32) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 33) (shufpsXmmXmmImm8Effect (π.pc code 33) 4 1 1 0x0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[57, 57]
    (.letOp (n := 66) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (shufpsXmmXmmImm8Effect (π.pc code 33) 4 1 1 0x0) (Reg.operands [.xmm 1, .xmm 1] [])) #v[57, 57]
    (.letOp (n := 67) (.out (π.pc code 34) (addR64R64Effect (π.pc code 34) 2 14) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 14] []) (.reg (.gpr 2))) #v[63, 14]
    (.letOp (n := 68) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (addR64R64Effect (π.pc code 34) 2 14) (Reg.operands [.gpr 2, .gpr 14] [])) #v[63, 14]
    (.letOp (n := 69) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (fun _ => nopEffect (π.pc code 35) 11) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 59), (1, 1), (2, 67), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (22, 22), (24, 65), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (leaR32Effect (π.pc code 24) 3 0 (.base 5 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (leaR32Effect (π.pc code 24) 3 0 (.base 5 (.d8 0xff))) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 25) (ForAllInputs (DataStorePre (π.pc code 25) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 25) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 25) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 58) (.out (π.pc code 26) (cmpR32Imm8Effect (π.pc code 26) 3 0 0x2) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 59) (.out (π.pc code 26) (cmpR32Imm8Effect (π.pc code 26) 3 0 0x2) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (cmpR32Imm8Effect (π.pc code 26) 3 0 0x2) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 6)) #v[58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 41, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (16, 58), (19, 59), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (16, 58), (19, 59), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (leaR64Effect (π.pc code 21) 0 (.base 7 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (leaR64Effect (π.pc code 21) 0 (.base 7 (.d8 0x14))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 22) (cmpR64R64Effect (π.pc code 22) 14 0) (EffectPart.reads (.flag .CF) [.gpr 14, .gpr 0] []) (.flag .CF)) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (cmpR64R64Effect (π.pc code 22) 14 0) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 55]
    (.letOp (n := 59) (.pure (condOp 2)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 36, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (16, 57), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (16, 57), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movsxdR64R32Effect (π.pc code 15) 3 1 5) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movsxdR64R32Effect (π.pc code 15) 3 1 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 16) (movR32R32Effect (π.pc code 16) 2 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR32R32Effect (π.pc code 16) 2 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 17) (leaR64Effect (π.pc code 17) 0 (.sib 6 (some 1) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 1] []) (.reg (.gpr 0))) #v[6, 55]
    (.letOp (n := 60) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (leaR64Effect (π.pc code 17) 0 (.sib 6 (some 1) 2 .none)) (Reg.operands [.gpr 6, .gpr 1] [])) #v[6, 55]
    (.letOp (n := 61) (.out (π.pc code 18) (leaR64Effect (π.pc code 18) 6 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 62) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (leaR64Effect (π.pc code 18) 6 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 63) (.out (π.pc code 19) (cmpR64R64Effect (π.pc code 19) 6 0) (EffectPart.reads (.flag .CF) [.gpr 6, .gpr 0] []) (.flag .CF)) #v[61, 59]
    (.letOp (n := 64) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (cmpR64R64Effect (π.pc code 19) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[61, 59]
    (.letOp (n := 65) (.pure (condOp 3)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 4, RegMap.args [(0, 59), (1, 55), (2, 57), (4, 4), (5, 5), (6, 61), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (16, 63), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 3, RegMap.args [(0, 59), (1, 55), (2, 57), (4, 4), (5, 5), (6, 61), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (16, 63), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR32Imm32Effect (π.pc code 12) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32Imm32Effect (π.pc code 12) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 13) (cmpR32Imm8Effect (π.pc code 13) 3 5 0x1) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (cmpR32Imm8Effect (π.pc code 13) 3 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 36, RegMap.args [(1, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 57), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(1, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (14, 14), (19, 57), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 12 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 71) (.out (π.pc code 8) (subR64Imm8Effect (π.pc code 8) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (subR64Imm8Effect (π.pc code 8) 4 0x18) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 9) (movR32M32LowEffect (π.pc code 9) 5 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 7] []) (.reg (.gpr 5))) #v[7]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 9) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 9) 5 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 75) (.out (π.pc code 10) (testR32R32Effect (π.pc code 10) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[73, 73]
    (.letOp (n := 76) (.out (π.pc code 10) (testR32R32Effect (π.pc code 10) 2 5 5) (EffectPart.reads (.flag .SF) [.gpr 5, .gpr 5] []) (.flag .SF)) #v[73, 73]
    (.letOp (n := 77) (.out (π.pc code 10) (testR32R32Effect (π.pc code 10) 2 5 5) (EffectPart.reads (.flag .OF) [.gpr 5, .gpr 5] []) (.flag .OF)) #v[73, 73]
    (.letOp (n := 78) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR32R32Effect (π.pc code 10) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[73, 73]
    (.letOp (n := 79) (.pure (condOp 14)) #v[75, 76, 77]
    (.terminate (.condBr (Fin.last 79) ⟨.local 26, RegMap.args [(1, 1), (3, 3), (4, 71), (5, 73), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 59), (15, 15), (19, 75), (20, 76), (21, 77), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩ ⟨.local 1, RegMap.args [(1, 1), (3, 3), (4, 71), (5, 73), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 59), (15, 15), (19, 75), (20, 76), (21, 77), (22, 22), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) (.node (b39 π) .nil .nil) .nil)) (.node (b11 π) (.node
    (b19 π) (.node (b35 π) .nil .nil) .nil) (.node (b27 π) .nil .nil))) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π) (.node
    (b41 π) .nil .nil) .nil)) (.node (b13 π) (.node (b21 π) (.node (b37 π) .nil .nil) .nil) (.node
    (b29 π) .nil .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node
    (b32 π) .nil .nil) .nil) (.node (b24 π) (.node (b40 π) .nil .nil) .nil)) (.node (b12 π) (.node
    (b20 π) (.node (b36 π) .nil .nil) .nil) (.node (b28 π) .nil .nil))) (.node (b6 π) (.node
    (b10 π) (.node (b18 π) (.node (b34 π) .nil .nil) .nil) (.node (b26 π) (.node
    (b42 π) .nil .nil) .nil)) (.node (b14 π) (.node (b22 π) (.node (b38 π) .nil .nil) .nil) (.node
    (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"sample.part.0", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x404c80 : Nat := 0
noncomputable abbrev block_0x404c9e : Nat := 1
noncomputable abbrev block_0x404cac : Nat := 2
noncomputable abbrev block_0x404cbe : Nat := 3
noncomputable abbrev block_0x404ccb : Nat := 4
noncomputable abbrev block_0x404cdb : Nat := 5
noncomputable abbrev block_0x404d00 : Nat := 6
noncomputable abbrev block_0x404d13 : Nat := 7
noncomputable abbrev block_0x404d1e : Nat := 8
noncomputable abbrev block_0x404d27 : Nat := 9
noncomputable abbrev block_0x404d4c : Nat := 10
noncomputable abbrev block_0x404d51 : Nat := 11
noncomputable abbrev block_0x404d66 : Nat := 12
noncomputable abbrev block_0x404d6b : Nat := 13
noncomputable abbrev block_0x404d80 : Nat := 14
noncomputable abbrev block_0x404d94 : Nat := 15
noncomputable abbrev block_0x404db0 : Nat := 16
noncomputable abbrev block_0x404dcd : Nat := 17
noncomputable abbrev block_0x404de7 : Nat := 18
noncomputable abbrev block_0x404df2 : Nat := 19
noncomputable abbrev block_0x404e20 : Nat := 20
noncomputable abbrev block_0x404e35 : Nat := 21
noncomputable abbrev block_0x404e40 : Nat := 22
noncomputable abbrev block_0x404e49 : Nat := 23
noncomputable abbrev block_0x404e6a : Nat := 24
noncomputable abbrev block_0x404e6f : Nat := 25
noncomputable abbrev block_0x404e81 : Nat := 26
noncomputable abbrev block_0x404eac : Nat := 27
noncomputable abbrev block_0x404edb : Nat := 28
noncomputable abbrev block_0x404ee4 : Nat := 29
noncomputable abbrev block_0x404ee8 : Nat := 30
noncomputable abbrev block_0x404f00 : Nat := 31
noncomputable abbrev block_0x404f09 : Nat := 32
noncomputable abbrev block_0x404f14 : Nat := 33
noncomputable abbrev block_0x404f28 : Nat := 34
noncomputable abbrev block_0x404f40 : Nat := 35
noncomputable abbrev block_0x404f60 : Nat := 36
noncomputable abbrev block_0x404f80 : Nat := 37
noncomputable abbrev block_0x404f99 : Nat := 38
noncomputable abbrev block_0x404fa3 : Nat := 39
noncomputable abbrev block_0x404faf : Nat := 40
noncomputable abbrev block_0x404fb8 : Nat := 41
noncomputable abbrev block_0x404fc1 : Nat := 42

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 43 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 43 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.sample_part_0
