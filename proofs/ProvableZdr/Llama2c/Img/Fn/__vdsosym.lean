/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bt
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__vdsosym

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x31, 0xC0, 0x49, 0x89, 0xF7, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48,
    0x83, 0xEC, 0x28, 0x48, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x7C, 0x24, 0x08, 0xEB,
    0x23, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F,
    0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xC0, 0x02, 0x48, 0x8B, 0x14, 0xC1, 0x48, 0x83, 0xFA, 0x21, 0x74, 0x16, 0x48, 0x85,
    0xD2, 0x75, 0xED, 0x31, 0xC0, 0x48, 0x83, 0xC4, 0x28, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41,
    0x5E, 0x41, 0x5F, 0xC3, 0x48, 0x8B, 0x7C, 0xC1, 0x08, 0x48, 0x85, 0xFF, 0x74, 0xE5, 0x48, 0x8B,
    0x57, 0x20, 0x44, 0x0F, 0xB7, 0x47, 0x38, 0x31, 0xC0, 0x31, 0xC9, 0x49, 0xC7, 0xC4, 0xFF, 0xFF,
    0xFF, 0xFF, 0x48, 0x01, 0xFA, 0xEB, 0x4F, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E,
    0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x90,
    0x4C, 0x8B, 0x62, 0x08, 0x49, 0x01, 0xFC, 0x4C, 0x2B, 0x62, 0x10, 0x0F, 0xB7, 0x77, 0x36, 0x48,
    0x83, 0xC1, 0x01, 0x48, 0x01, 0xF2, 0x49, 0x39, 0xC8, 0x74, 0x15, 0x8B, 0x32, 0x83, 0xFE, 0x01,
    0x74, 0xDE, 0x83, 0xFE, 0x02, 0x75, 0xE4, 0x48, 0x8B, 0x42, 0x08, 0x48, 0x01, 0xF8, 0xEB, 0xDB,
    0x48, 0x85, 0xC0, 0x0F, 0x84, 0x5A, 0xFF, 0xFF, 0xFF, 0x49, 0x83, 0xFC, 0xFF, 0x0F, 0x84, 0x50,
    0xFF, 0xFF, 0xFF, 0x31, 0xC9, 0x45, 0x31, 0xC0, 0x31, 0xFF, 0x31, 0xF6, 0x45, 0x31, 0xED, 0x31,
    0xED, 0xEB, 0x18, 0x48, 0x81, 0xFB, 0xF0, 0xFF, 0xFF, 0x6F, 0x74, 0x4E, 0x48, 0x81, 0xFB, 0xFC,
    0xFF, 0xFF, 0x6F, 0x48, 0x0F, 0x44, 0xCA, 0x48, 0x83, 0xC0, 0x10, 0x48, 0x8B, 0x18, 0x48, 0x85,
    0xDB, 0x74, 0x3C, 0x48, 0x8B, 0x50, 0x08, 0x4C, 0x01, 0xE2, 0x48, 0x81, 0xFB, 0xF5, 0xFE, 0xFF,
    0x6F, 0x74, 0x18, 0x77, 0xCE, 0x48, 0x83, 0xFB, 0x05, 0x74, 0x15, 0x48, 0x83, 0xFB, 0x06, 0x74,
    0x14, 0x48, 0x83, 0xFB, 0x04, 0x48, 0x0F, 0x44, 0xF2, 0xEB, 0xCC, 0x48, 0x89, 0xD7, 0xEB, 0xC7,
    0x48, 0x89, 0xD5, 0xEB, 0xC2, 0x49, 0x89, 0xD5, 0xEB, 0xBD, 0x49, 0x89, 0xD0, 0xEB, 0xB8, 0x48,
    0x85, 0xED, 0x0F, 0x84, 0xDB, 0xFE, 0xFF, 0xFF, 0x4D, 0x85, 0xED, 0x0F, 0x84, 0xD2, 0xFE, 0xFF,
    0xFF, 0x48, 0x85, 0xC9, 0x4C, 0x0F, 0x44, 0xC3, 0x48, 0x85, 0xF6, 0x74, 0x0E, 0x44, 0x8B, 0x76,
    0x04, 0xBA, 0x27, 0x00, 0x00, 0x00, 0xE9, 0xCD, 0x00, 0x00, 0x00, 0x45, 0x31, 0xF6, 0x48, 0x85,
    0xFF, 0x74, 0xEE, 0x8B, 0x47, 0x08, 0x44, 0x8B, 0x1F, 0x4C, 0x8D, 0x54, 0xC7, 0x10, 0x4C, 0x89,
    0xD0, 0x4B, 0x8D, 0x34, 0x9A, 0xEB, 0x16, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x8B, 0x10, 0x49, 0x39, 0xD6, 0x4C, 0x0F, 0x42, 0xF2, 0x48, 0x83, 0xC0, 0x04, 0x48, 0x39, 0xF0,
    0x75, 0xEE, 0x4D, 0x85, 0xF6, 0x74, 0xBA, 0x8B, 0x47, 0x04, 0x49, 0x29, 0xC3, 0x4B, 0x8D, 0x04,
    0x9A, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x40, 0x00,
    0x49, 0x83, 0xC6, 0x01, 0x42, 0xF6, 0x44, 0xB0, 0xFC, 0x01, 0x74, 0xF4, 0xEB, 0x93, 0x66, 0x90,
    0x8B, 0x46, 0x10, 0x85, 0xC0, 0x74, 0x59, 0x48, 0x01, 0xC6, 0xF6, 0x46, 0x02, 0x01, 0x75, 0xF0,
    0x0F, 0xB7, 0x46, 0x04, 0x31, 0xF8, 0x66, 0xA9, 0xFF, 0x7F, 0x75, 0xE4, 0x8B, 0x46, 0x0C, 0x48,
    0x8B, 0x7C, 0x24, 0x08, 0x48, 0x89, 0x4C, 0x24, 0x18, 0x4C, 0x89, 0x44, 0x24, 0x10, 0x8B, 0x34,
    0x06, 0x48, 0x01, 0xEE, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x44, 0x24, 0x10, 0x48, 0x8B,
    0x4C, 0x24, 0x18, 0xBA, 0x27, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x75, 0x14, 0x49, 0x8B, 0x45, 0x08,
    0x4C, 0x01, 0xE0, 0xE9, 0xFD, 0xFD, 0xFF, 0xFF, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xC3, 0x01, 0x49, 0x83, 0xC5, 0x18, 0x4C, 0x39, 0xF3, 0x0F, 0x84, 0xE2, 0xFD, 0xFF,
    0xFF, 0x41, 0x0F, 0xB6, 0x45, 0x04, 0x89, 0xC6, 0x83, 0xE6, 0x0F, 0x0F, 0xA3, 0xF2, 0x73, 0xE0,
    0xC0, 0xE8, 0x04, 0xBE, 0x06, 0x04, 0x00, 0x00, 0x0F, 0xA3, 0xC6, 0x73, 0xD3, 0x66, 0x41, 0x83,
    0x7D, 0x06, 0x00, 0x74, 0xCB, 0x41, 0x8B, 0x75, 0x00, 0x4C, 0x89, 0xFF, 0x48, 0x89, 0x4C, 0x24,
    0x18, 0x4C, 0x89, 0x44, 0x24, 0x10, 0x48, 0x01, 0xEE, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8B,
    0x44, 0x24, 0x10, 0x48, 0x8B, 0x4C, 0x24, 0x18, 0xBA, 0x27, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x75,
    0x9F, 0x4D, 0x85, 0xC0, 0x74, 0x86, 0x41, 0x0F, 0xB7, 0x3C, 0x58, 0x48, 0x89, 0xCE, 0xE9, 0x37,
    0xFF, 0xFF, 0xFF]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 3), (0x7, 2), (0x9, 2), (0xb, 2), (0xd, 1), (0xe, 1),
    (0xf, 4), (0x13, 7), (0x1a, 5), (0x1f, 2), (0x40, 4), (0x44, 4), (0x48, 4), (0x4c, 2),
    (0x4e, 3), (0x51, 2), (0x53, 2), (0x55, 4), (0x59, 1), (0x5a, 1), (0x5b, 2), (0x5d, 2),
    (0x5f, 2), (0x61, 2), (0x63, 1), (0x64, 5), (0x69, 3), (0x6c, 2), (0x6e, 4), (0x72, 5),
    (0x77, 2), (0x79, 2), (0x7b, 7), (0x82, 3), (0x85, 2), (0xc0, 4), (0xc4, 3), (0xc7, 4),
    (0xcb, 4), (0xcf, 4), (0xd3, 3), (0xd6, 3), (0xd9, 2), (0xdb, 2), (0xdd, 3), (0xe0, 2),
    (0xe2, 3), (0xe5, 2), (0xe7, 4), (0xeb, 3), (0xee, 2), (0xf0, 3), (0xf3, 6), (0xf9, 4),
    (0xfd, 6), (0x103, 2), (0x105, 3), (0x108, 2), (0x10a, 2), (0x10c, 3), (0x10f, 2), (0x111, 2),
    (0x113, 7), (0x11a, 2), (0x11c, 7), (0x123, 4), (0x127, 4), (0x12b, 3), (0x12e, 3), (0x131, 2),
    (0x133, 4), (0x137, 3), (0x13a, 7), (0x141, 2), (0x143, 2), (0x145, 4), (0x149, 2), (0x14b, 4),
    (0x14f, 2), (0x151, 4), (0x155, 4), (0x159, 2), (0x15b, 3), (0x15e, 2), (0x160, 3), (0x163, 2),
    (0x165, 3), (0x168, 2), (0x16a, 3), (0x16d, 2), (0x16f, 3), (0x172, 6), (0x178, 3), (0x17b, 6),
    (0x181, 3), (0x184, 4), (0x188, 3), (0x18b, 2), (0x18d, 4), (0x191, 5), (0x196, 5), (0x19b, 3),
    (0x19e, 3), (0x1a1, 2), (0x1a3, 3), (0x1a6, 3), (0x1a9, 5), (0x1ae, 3), (0x1b1, 4), (0x1b5, 2),
    (0x1c0, 2), (0x1c2, 3), (0x1c5, 4), (0x1c9, 4), (0x1cd, 3), (0x1d0, 2), (0x1d2, 3), (0x1d5, 2),
    (0x1d7, 3), (0x1da, 3), (0x1dd, 4), (0x1e1, 11), (0x1ec, 4), (0x1f0, 4), (0x1f4, 6), (0x1fa, 2),
    (0x1fc, 2), (0x200, 3), (0x203, 2), (0x205, 2), (0x207, 3), (0x20a, 4), (0x20e, 2), (0x210, 4),
    (0x214, 2), (0x216, 4), (0x21a, 2), (0x21c, 3), (0x21f, 5), (0x224, 5), (0x229, 5), (0x22e, 3),
    (0x231, 3), (0x234, 5), (0x239, 5), (0x23e, 5), (0x243, 5), (0x248, 2), (0x24a, 2), (0x24c, 4),
    (0x250, 3), (0x253, 5), (0x260, 4), (0x264, 4), (0x268, 3), (0x26b, 6), (0x271, 5), (0x276, 2),
    (0x278, 3), (0x27b, 3), (0x27e, 2), (0x280, 3), (0x283, 5), (0x288, 3), (0x28b, 2), (0x28d, 6),
    (0x293, 2), (0x295, 4), (0x299, 3), (0x29c, 5), (0x2a1, 5), (0x2a6, 3), (0x2a9, 5), (0x2ae, 5),
    (0x2b3, 5), (0x2b8, 5), (0x2bd, 2), (0x2bf, 2), (0x2c1, 3), (0x2c4, 2), (0x2c6, 5), (0x2cb, 3),
    (0x2ce, 5)]
  relocs := [⟨0x16, .pc32, "__libc", 4⟩, ⟨0x235, .plt32, "strcmp", (-4)⟩,
    ⟨0x2aa, .plt32, "strcmp", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0xe (.node 0x4c (.node 0x72 (.node 0x111
    (.node 0x1fa .nil .nil) .nil) (.node 0x17b (.node 0x276 .nil .nil) .nil)) (.node 0xe0
    (.node 0x14b (.node 0x22e .nil .nil) .nil) (.node 0x1b5 (.node 0x2ae .nil .nil) .nil)))
    (.node 0x5d (.node 0xc7 (.node 0x131 (.node 0x210 .nil .nil) .nil) (.node 0x19b
    (.node 0x28d .nil .nil) .nil)) (.node 0xf9 (.node 0x163 (.node 0x24c .nil .nil) .nil)
    (.node 0x1d5 (.node 0x2cb .nil .nil) .nil)))) (.node 0x1f (.node 0x55 (.node 0x82 (.node 0x123
    (.node 0x205 .nil .nil) .nil) (.node 0x18b (.node 0x280 .nil .nil) .nil)) (.node 0xeb
    (.node 0x159 (.node 0x23e .nil .nil) .nil) (.node 0x1c9 (.node 0x2bf .nil .nil) .nil)))
    (.node 0x64 (.node 0xd6 (.node 0x141 (.node 0x21c .nil .nil) .nil) (.node 0x1a6
    (.node 0x29c .nil .nil) .nil)) (.node 0x108 (.node 0x16d (.node 0x264 .nil .nil) .nil)
    (.node 0x1e1 .nil .nil))))) (.node 0xb (.node 0x13 (.node 0x51 (.node 0x79 (.node 0x11a
    (.node 0x200 .nil .nil) .nil) (.node 0x184 (.node 0x27b .nil .nil) .nil)) (.node 0xe5
    (.node 0x151 (.node 0x234 .nil .nil) .nil) (.node 0x1c2 (.node 0x2b8 .nil .nil) .nil)))
    (.node 0x61 (.node 0xcf (.node 0x137 (.node 0x216 .nil .nil) .nil) (.node 0x1a1
    (.node 0x295 .nil .nil) .nil)) (.node 0x103 (.node 0x168 (.node 0x253 .nil .nil) .nil)
    (.node 0x1da .nil .nil)))) (.node 0x44 (.node 0x5a (.node 0xc0 (.node 0x12b
    (.node 0x20a .nil .nil) .nil) (.node 0x191 (.node 0x288 .nil .nil) .nil)) (.node 0xf0
    (.node 0x15e (.node 0x248 .nil .nil) .nil) (.node 0x1d0 (.node 0x2c4 .nil .nil) .nil)))
    (.node 0x6c (.node 0xdb (.node 0x145 (.node 0x224 .nil .nil) .nil) (.node 0x1ae
    (.node 0x2a6 .nil .nil) .nil)) (.node 0x10c (.node 0x172 (.node 0x26b .nil .nil) .nil)
    (.node 0x1f0 .nil .nil)))))) (.node 0x4 (.node 0x9 (.node 0xf (.node 0x4e (.node 0x77
    (.node 0x113 (.node 0x1fc .nil .nil) .nil) (.node 0x181 (.node 0x278 .nil .nil) .nil))
    (.node 0xe2 (.node 0x14f (.node 0x231 .nil .nil) .nil) (.node 0x1c0
    (.node 0x2b3 .nil .nil) .nil))) (.node 0x5f (.node 0xcb (.node 0x133
    (.node 0x214 .nil .nil) .nil) (.node 0x19e (.node 0x293 .nil .nil) .nil)) (.node 0xfd
    (.node 0x165 (.node 0x250 .nil .nil) .nil) (.node 0x1d7 (.node 0x2ce .nil .nil) .nil))))
    (.node 0x40 (.node 0x59 (.node 0x85 (.node 0x127 (.node 0x207 .nil .nil) .nil) (.node 0x18d
    (.node 0x283 .nil .nil) .nil)) (.node 0xee (.node 0x15b (.node 0x243 .nil .nil) .nil)
    (.node 0x1cd (.node 0x2c1 .nil .nil) .nil))) (.node 0x69 (.node 0xd9 (.node 0x143
    (.node 0x21f .nil .nil) .nil) (.node 0x1a9 (.node 0x2a1 .nil .nil) .nil)) (.node 0x10a
    (.node 0x16f (.node 0x268 .nil .nil) .nil) (.node 0x1ec .nil .nil))))) (.node 0xd (.node 0x1a
    (.node 0x53 (.node 0x7b (.node 0x11c (.node 0x203 .nil .nil) .nil) (.node 0x188
    (.node 0x27e .nil .nil) .nil)) (.node 0xe7 (.node 0x155 (.node 0x239 .nil .nil) .nil)
    (.node 0x1c5 (.node 0x2bd .nil .nil) .nil))) (.node 0x63 (.node 0xd3 (.node 0x13a
    (.node 0x21a .nil .nil) .nil) (.node 0x1a3 (.node 0x299 .nil .nil) .nil)) (.node 0x105
    (.node 0x16a (.node 0x260 .nil .nil) .nil) (.node 0x1dd .nil .nil)))) (.node 0x48 (.node 0x5b
    (.node 0xc4 (.node 0x12e (.node 0x20e .nil .nil) .nil) (.node 0x196
    (.node 0x28b .nil .nil) .nil)) (.node 0xf3 (.node 0x160 (.node 0x24a .nil .nil) .nil)
    (.node 0x1d2 (.node 0x2c6 .nil .nil) .nil))) (.node 0x6e (.node 0xdd (.node 0x149
    (.node 0x229 .nil .nil) .nil) (.node 0x1b1 (.node 0x2a9 .nil .nil) .nil)) (.node 0x10f
    (.node 0x178 (.node 0x271 .nil .nil) .nil) (.node 0x1f4 .nil .nil)))))))
  firsts := (.node 0x0 (.node 0xc (.node 0x10 (.node 0x1e (.node 0x37 (.node 0x5e .nil .nil)
    (.node 0x8b .nil .nil)) (.node 0x4d (.node 0x76 .nil .nil) (.node 0xa9 .nil .nil)))
    (.node 0x2d (.node 0x44 (.node 0x67 .nil .nil) (.node 0x9c .nil .nil)) (.node 0x56
    (.node 0x81 .nil .nil) .nil))) (.node 0x13 (.node 0x28 (.node 0x40 (.node 0x64 .nil .nil)
    (.node 0x97 .nil .nil)) (.node 0x51 (.node 0x7d .nil .nil) (.node 0xb4 .nil .nil)))
    (.node 0x32 (.node 0x48 (.node 0x70 .nil .nil) (.node 0xa3 .nil .nil)) (.node 0x5a
    (.node 0x85 .nil .nil) .nil)))) (.node 0xd (.node 0x12 (.node 0x25 (.node 0x39
    (.node 0x60 .nil .nil) (.node 0x92 .nil .nil)) (.node 0x4f (.node 0x78 .nil .nil)
    (.node 0xaf .nil .nil))) (.node 0x30 (.node 0x45 (.node 0x6a .nil .nil)
    (.node 0x9e .nil .nil)) (.node 0x58 (.node 0x84 .nil .nil) .nil))) (.node 0x1b (.node 0x2b
    (.node 0x42 (.node 0x65 .nil .nil) (.node 0x9a .nil .nil)) (.node 0x54 (.node 0x80 .nil .nil)
    (.node 0xb6 .nil .nil))) (.node 0x35 (.node 0x4c (.node 0x74 .nil .nil)
    (.node 0xa7 .nil .nil)) (.node 0x5c (.node 0x87 .nil .nil) .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 0] (.node [2] (.node [2, 1]
    (.node [2, 2, 2, 2, 2, 2, 0] (.node [2, 1] (.node [2, 1] .nil .nil)
    (.node [2, 2, 1, 1, 2, 2, 3] .nil .nil)) (.node [2, 1] (.node [2, 1] .nil .nil)
    (.node [2, 2, 1, 1, 2, 3] .nil .nil))) (.node [2, 2, 1] (.node [2] (.node [2, 2, 1] .nil .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 0] (.node [2, 2, 1] .nil .nil) .nil)))
    (.node [2, 3, 3, 3, 3, 3, 3, 3] (.node [2, 2, 2] (.node [2, 1] (.node [2] .nil .nil)
    (.node [2, 2, 0] .nil .nil)) (.node [2, 2, 0] (.node [2, 2, 1] .nil .nil)
    (.node [2, 1] .nil .nil))) (.node [2, 2, 0] (.node [2, 2, 3, 1] (.node [2, 2, 2, 2] .nil .nil)
    (.node [2, 2, 2, 1] .nil .nil)) (.node [2, 0] (.node [2, 1] .nil .nil) .nil))))
    (.node [2, 2, 1] (.node [2] (.node [2, 2, 2] (.node [2, 2, 2, 2, 2, 2, 0]
    (.node [2, 2, 2, 1] .nil .nil) (.node [2, 2, 2, 2, 1] .nil .nil)) (.node [2, 1]
    (.node [2, 2, 2, 1, 1] .nil .nil) (.node [2, 2, 2, 2, 1] .nil .nil))) (.node [2, 1]
    (.node [2, 2, 1] (.node [2, 2, 2, 2, 2, 0] .nil .nil) (.node [2, 2, 2, 2, 1] .nil .nil))
    (.node [2, 0] (.node [2] .nil .nil) .nil))) (.node [2, 2, 1] (.node [2, 1] (.node [2, 2]
    (.node [2, 0] .nil .nil) (.node [2, 2] .nil .nil)) (.node [2, 0] (.node [0] .nil .nil)
    (.node [2, 2, 0] .nil .nil))) (.node [2, 1] (.node [1] (.node [2, 1] .nil .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 1] (.node [2, 2, 2, 1] .nil .nil) .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fff8 (.node 0x6dff81ffc08fd3 (.node 0x6dff81ffc08fd7 (.node 0x6dff81ffc08ed0
    (.node 0x6dff81ffc09fd7 (.node 0x6dff81ffc0bffe .nil .nil) (.node 0x6dff81ffc0ff7e .nil .nil))
    (.node 0x6dff81ffc0bfff (.node 0x6dff81ffc0fffa .nil .nil)
    (.node 0x6dff81ffc0ff3f .nil .nil))) (.node 0x6dff81ffc09f97 (.node 0x6dff81ffc0bff7
    (.node 0x6dff81ffc0bffa .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0bfd7
    (.node 0x6dff81ffc0fffe .nil .nil) .nil))) (.node 0x6dff81ffc00fd7 (.node 0x6dff81ffc09f97
    (.node 0x6dff81ffc0bfff (.node 0x6dff81ffc0bffa .nil .nil) (.node 0x6dff81ffc03fd6 .nil .nil))
    (.node 0x6dff81ffc0bfff (.node 0x6dff81ffc0fffb .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil))) (.node 0x6dff81ffc09f96 (.node 0x6dff81ffc0bffb
    (.node 0x6dff81ffc0fffb .nil .nil) (.node 0x6dff81ffc0ffbf .nil .nil)) (.node 0x6dff81ffc0bef7
    (.node 0x6dff81ffc0fffe .nil .nil) .nil)))) (.node 0x6dff81ffc08fd3 (.node 0x6dff81ffc00fd6
    (.node 0x6dff81ffc08f97 (.node 0x6dff81ffc09e15 (.node 0x6dff81ffc0bffa .nil .nil)
    (.node 0x6dff81ffc0fef9 .nil .nil)) (.node 0x6dff81ffc0bfff (.node 0x6dff81ffc0fffa .nil .nil)
    (.node 0x6dff81ffc0fef9 .nil .nil))) (.node 0x6dff81ffc09fd7 (.node 0x6dff81ffc0bff7
    (.node 0x6dff81ffc0f3ba .nil .nil) (.node 0x6dff81ffc0ffbe .nil .nil)) (.node 0x6dff81ffc09ff7
    (.node 0x6dff81ffc0ffff .nil .nil) .nil))) (.node 0x6dff81ffc08f57 (.node 0x6dff81ffc09fd7
    (.node 0x6dff81ffc0bfff (.node 0x6dff81ffc0fffa .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil))
    (.node 0x6dff81ffc0bf77 (.node 0x6dff81ffc0fffa .nil .nil)
    (.node 0x6dff81ffc0ff3e .nil .nil))) (.node 0x6dff81ffc09fd7 (.node 0x6dff81ffc9bfff
    (.node 0x6dff81ffc0fffb .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0bffe
    (.node 0x6dff81ffc0fffe .nil .nil) .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 182) (movzxR32M16Effect (π.pc code 182) 5 7 (.sib 8 (some 3) 1 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 8, .gpr 3] []) (.reg (.gpr 7))) #v[8, 3]
    (.letOp (n := 56) (.exec (π.pc code 182) (ForAllInputs (DataLoadPre (π.pc code 182) (fun s => AddrMode.addr (.sib 8 (some 3) 1 .none) s ((π.pc code 182) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 182) 5 7 (.sib 8 (some 3) 1 .none)) (Reg.operands [.gpr 8, .gpr 3] [])) #v[8, 3]
    (.letOp (n := 57) (.out (π.pc code 183) (movR64R64Effect (π.pc code 183) 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1] []) (.reg (.gpr 6))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 183) (fun s => s.RIP = (π.pc code 183)) (movR64R64Effect (π.pc code 183) 6 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 45, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 180) (testR64R64Effect (π.pc code 180) 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[8, 8]
    (.letOp (n := 56) (.exec (π.pc code 180) (fun s => s.RIP = (π.pc code 180)) (testR64R64Effect (π.pc code 180) 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 49, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 58, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 175) (movR64M64Effect (π.pc code 175) 8 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 175) (ForAllInputs (DataLoadPre (π.pc code 175) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 175) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 175) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 176) (movR64M64Effect (π.pc code 176) 1 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 176) (ForAllInputs (DataLoadPre (π.pc code 176) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 176) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 176) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 177) (movR32Imm32Effect (π.pc code 177) 5 2 0x27) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 177) (fun s => s.RIP = (π.pc code 177)) (movR32Imm32Effect (π.pc code 177) 5 2 0x27) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 178) (testR32R32Effect (π.pc code 178) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 62) (.exec (π.pc code 178) (fun s => s.RIP = (π.pc code 178)) (testR32R32Effect (π.pc code 178) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 50, RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 57, RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 169) (movR32M32Effect (π.pc code 169) 6 (.base 13 (.d8 0x0))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 13] []) (.reg (.gpr 6))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 169) (ForAllInputs (DataLoadPre (π.pc code 169) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 169) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 169) 6 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 170) (movR64R64Effect (π.pc code 170) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 170) (fun s => s.RIP = (π.pc code 170)) (movR64R64Effect (π.pc code 170) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 171) (ForAllInputs (DataStorePre (π.pc code 171) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 171) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 171) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 60) (.exec (π.pc code 172) (ForAllInputs (DataStorePre (π.pc code 172) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 172) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 172) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 61) (.out (π.pc code 173) (addR64R64Effect (π.pc code 173) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 5] []) (.reg (.gpr 6))) #v[55, 5]
    (.letOp (n := 62) (.exec (π.pc code 173) (fun s => s.RIP = (π.pc code 173)) (addR64R64Effect (π.pc code 173) 6 5) (Reg.operands [.gpr 6, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 63) (.out (π.pc code 174) (callEffect (fun _ => (π.sym "strcmp")) (π.pc code 175)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 174) (ForAllInputs (DataPushPre (π.pc code 174))) (callEffect (fun _ => (π.sym "strcmp")) (π.pc code 175)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 175⟩) #v[]
    (.terminate (.call ⟨.fn "strcmp", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 56, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 167) (cmpMImm8Effect (π.pc code 167) 6 16 (.base 13 (.d8 0x6)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 13] []) (.flag .ZF)) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 167) (ForAllInputs (DataLoadPre (π.pc code 167) (fun s => AddrMode.addr (.base 13 (.d8 0x6)) s ((π.pc code 167) + BitVec.ofNat 64 6)) 2)) (cmpMImm8Effect (π.pc code 167) 6 16 (.base 13 (.d8 0x6)) 0x0) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 50, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 55, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 163) (shrR8Effect (π.pc code 163) 3 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (shrR8Effect (π.pc code 163) 3 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 164) (movR32Imm32Effect (π.pc code 164) 5 6 0x406) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 164) (fun s => s.RIP = (π.pc code 164)) (movR32Imm32Effect (π.pc code 164) 5 6 0x406) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 165) (btR32R32Effect (π.pc code 165) 3 6 0) (Reg.operands [.gpr 6, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .CF)) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (btR32R32Effect (π.pc code 165) 3 6 0) (Reg.operands [.gpr 6, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57, 55]
    (.letOp (n := 61) (.pure (condOp 3)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 50, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 54, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 158) (movzxR32M8Effect (π.pc code 158) 5 0 (.base 13 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 158) (ForAllInputs (DataLoadPre (π.pc code 158) (fun s => AddrMode.addr (.base 13 (.d8 0x4)) s ((π.pc code 158) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 158) 5 0 (.base 13 (.d8 0x4))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 159) (movR32R32Effect (π.pc code 159) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movR32R32Effect (π.pc code 159) 2 6 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 160) (andR32Imm8Effect (π.pc code 160) 3 6 0xf) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (andR32Imm8Effect (π.pc code 160) 3 6 0xf) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 161) (btR32R32Effect (π.pc code 161) 3 2 6) (Reg.operands [.gpr 2, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .CF)) #v[2, 59]
    (.letOp (n := 62) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (btR32R32Effect (π.pc code 161) 3 2 6) (Reg.operands [.gpr 2, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[2, 59]
    (.letOp (n := 63) (.pure (condOp 3)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 50, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 53, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 156) (cmpR64R64Effect (π.pc code 156) 3 14) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 14] []) (.flag .ZF)) #v[3, 14]
    (.letOp (n := 56) (.exec (π.pc code 156) (fun s => s.RIP = (π.pc code 156)) (cmpR64R64Effect (π.pc code 156) 3 14) (Reg.operands [.gpr 3, .gpr 14] [])) #v[3, 14]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 52, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 154) (addR64Imm8Effect (π.pc code 154) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (addR64Imm8Effect (π.pc code 154) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 155) (addR64Imm8Effect (π.pc code 155) 13 0x18) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (addR64Imm8Effect (π.pc code 155) 13 0x18) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 51, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 151) (movR64M64Effect (π.pc code 151) 0 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 151) (ForAllInputs (DataLoadPre (π.pc code 151) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 151) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 151) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 152) (addR64R64Effect (π.pc code 152) 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 12] []) (.reg (.gpr 0))) #v[55, 12]
    (.letOp (n := 58) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (addR64R64Effect (π.pc code 152) 0 12) (Reg.operands [.gpr 0, .gpr 12] [])) #v[55, 12]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 146) (movR64M64Effect (π.pc code 146) 8 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 146) (ForAllInputs (DataLoadPre (π.pc code 146) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 146) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 146) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 147) (movR64M64Effect (π.pc code 147) 1 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 147) (ForAllInputs (DataLoadPre (π.pc code 147) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 147) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 147) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 148) (movR32Imm32Effect (π.pc code 148) 5 2 0x27) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (movR32Imm32Effect (π.pc code 148) 5 2 0x27) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 149) (testR32R32Effect (π.pc code 149) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 62) (.exec (π.pc code 149) (fun s => s.RIP = (π.pc code 149)) (testR32R32Effect (π.pc code 149) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 50, RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 49, RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b47 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 139) (movR32M32LowEffect (π.pc code 139) 0 (.base 6 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 139) (ForAllInputs (DataLoadPre (π.pc code 139) (fun s => AddrMode.addr (.base 6 (.d8 0xc)) s ((π.pc code 139) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 139) 0 (.base 6 (.d8 0xc))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 140) (movR64M64Effect (π.pc code 140) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 140) (ForAllInputs (DataLoadPre (π.pc code 140) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 140) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 140) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 141) (ForAllInputs (DataStorePre (π.pc code 141) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 141) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 141) 1 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 60) (.exec (π.pc code 142) (ForAllInputs (DataStorePre (π.pc code 142) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 142) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 142) 8 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 8, .gpr 4] [])) #v[8, 4]
    (.letOp (n := 61) (.out (π.pc code 143) (movR32M32LowEffect (π.pc code 143) 6 (.sib 6 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[6, 55]
    (.letOp (n := 62) (.exec (π.pc code 143) (ForAllInputs (DataLoadPre (π.pc code 143) (fun s => AddrMode.addr (.sib 6 (some 0) 0 .none) s ((π.pc code 143) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 143) 6 (.sib 6 (some 0) 0 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 55]
    (.letOp (n := 63) (.out (π.pc code 144) (addR64R64Effect (π.pc code 144) 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 5] []) (.reg (.gpr 6))) #v[61, 5]
    (.letOp (n := 64) (.exec (π.pc code 144) (fun s => s.RIP = (π.pc code 144)) (addR64R64Effect (π.pc code 144) 6 5) (Reg.operands [.gpr 6, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 65) (.out (π.pc code 145) (callEffect (fun _ => (π.sym "strcmp")) (π.pc code 146)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 145) (ForAllInputs (DataPushPre (π.pc code 145))) (callEffect (fun _ => (π.sym "strcmp")) (π.pc code 146)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 146⟩) #v[]
    (.terminate (.call ⟨.fn "strcmp", RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 65), (5, 5), (6, 63), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 48, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 135) (movzxR32M16Effect (π.pc code 135) 4 0 (.base 6 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 135) (ForAllInputs (DataLoadPre (π.pc code 135) (fun s => AddrMode.addr (.base 6 (.d8 0x4)) s ((π.pc code 135) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 135) 4 0 (.base 6 (.d8 0x4))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 136) (xorR32R32Effect (π.pc code 136) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[55, 7]
    (.letOp (n := 58) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (xorR32R32Effect (π.pc code 136) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 59) (.out (π.pc code 137) (testAxImm16Effect (π.pc code 137) 0x7fff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (testAxImm16Effect (π.pc code 137) 0x7fff) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 43, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 47, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 133) (testM8Imm8Effect (π.pc code 133) 4 (.base 6 (.d8 0x2)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 133) (ForAllInputs (DataLoadPre (π.pc code 133) (fun s => AddrMode.addr (.base 6 (.d8 0x2)) s ((π.pc code 133) + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect (π.pc code 133) 4 (.base 6 (.d8 0x2)) 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 43, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 46, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 132) (addR64R64Effect (π.pc code 132) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[6, 0]
    (.letOp (n := 56) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (addR64R64Effect (π.pc code 132) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 0]
    (.terminate (.br ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 129) (movR32M32LowEffect (π.pc code 129) 0 (.base 6 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 129) (ForAllInputs (DataLoadPre (π.pc code 129) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 129) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 129) 0 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 130) (testR32R32Effect (π.pc code 130) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (testR32R32Effect (π.pc code 130) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 50, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 44, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b42 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 34, RegMap.args (entryMap (live 42)) 55⟩)

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 125) (addR64Imm8Effect (π.pc code 125) 14 0x1) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14] []) (.reg (.gpr 14))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (addR64Imm8Effect (π.pc code 125) 14 0x1) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 126) (testM8Imm8Effect (π.pc code 126) 6 (.sib 0 (some 14) 2 (.d8 0xfc)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 14] []) (.flag .ZF)) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 126) (ForAllInputs (DataLoadPre (π.pc code 126) (fun s => AddrMode.addr (.sib 0 (some 14) 2 (.d8 0xfc)) s ((π.pc code 126) + BitVec.ofNat 64 6)) 1)) (testM8Imm8Effect (π.pc code 126) 6 (.sib 0 (some 14) 2 (.d8 0xfc)) 0x1) (Reg.operands [.gpr 0, .gpr 14] [])) #v[0, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 41, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 42, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 120) (movR32M32LowEffect (π.pc code 120) 0 (.base 7 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 120) (ForAllInputs (DataLoadPre (π.pc code 120) (fun s => AddrMode.addr (.base 7 (.d8 0x4)) s ((π.pc code 120) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 120) 0 (.base 7 (.d8 0x4))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 121) (subR64R64Effect (π.pc code 121) 11 0) (EffectPart.reads (.reg (.gpr 11)) [.gpr 11, .gpr 0] []) (.reg (.gpr 11))) #v[11, 55]
    (.letOp (n := 58) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (subR64R64Effect (π.pc code 121) 11 0) (Reg.operands [.gpr 11, .gpr 0] [])) #v[11, 55]
    (.letOp (n := 59) (.out (π.pc code 122) (leaR64Effect (π.pc code 122) 0 (.sib 10 (some 11) 2 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 10, .gpr 11] []) (.reg (.gpr 0))) #v[10, 57]
    (.letOp (n := 60) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (leaR64Effect (π.pc code 122) 0 (.sib 10 (some 11) 2 .none)) (Reg.operands [.gpr 10, .gpr 11] [])) #v[10, 57]
    (.letOp (n := 61) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (fun _ => nopEffect (π.pc code 123) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (fun _ => nopEffect (π.pc code 124) 4) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 41, RegMap.args [(0, 59), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 118) (testR64R64Effect (π.pc code 118) 14 14) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 14] []) (.flag .ZF)) #v[14, 14]
    (.letOp (n := 56) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (testR64R64Effect (π.pc code 118) 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 34, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 40, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (cmpR64R64Effect (π.pc code 116) 0 6) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 6] []) (.flag .ZF)) #v[0, 6]
    (.letOp (n := 56) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (cmpR64R64Effect (π.pc code 116) 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[0, 6]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 37, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 39, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 112) (movR32M32LowEffect (π.pc code 112) 2 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 112) (ForAllInputs (DataLoadPre (π.pc code 112) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 112) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 112) 2 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 113) (cmpR64R64Effect (π.pc code 113) 14 2) (EffectPart.reads (.flag .CF) [.gpr 14, .gpr 2] []) (.flag .CF)) #v[14, 55]
    (.letOp (n := 58) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (cmpR64R64Effect (π.pc code 113) 14 2) (Reg.operands [.gpr 14, .gpr 2] [])) #v[14, 55]
    (.letOp (n := 59) (.out (π.pc code 114) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 114) 4 14 2)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 14))) #v[14, 55, 57]
    (.letOp (n := 60) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (atFlags (condHolds 2) (cmovR64R64Effect (π.pc code 114) 4 14 2)) (Reg.operands [.gpr 14, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[14, 55, 57]
    (.letOp (n := 61) (.out (π.pc code 115) (addR64Imm8Effect (π.pc code 115) 0 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (addR64Imm8Effect (π.pc code 115) 0 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (movR32M32LowEffect (π.pc code 106) 0 (.base 7 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 106) (ForAllInputs (DataLoadPre (π.pc code 106) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 106) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 106) 0 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 107) (movR32M32Effect (π.pc code 107) 11 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 11)) [.gpr 7] []) (.reg (.gpr 11))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 107) (ForAllInputs (DataLoadPre (π.pc code 107) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 107) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 107) 11 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 108) (leaR64Effect (π.pc code 108) 10 (.sib 7 (some 0) 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 7, .gpr 0] []) (.reg (.gpr 10))) #v[7, 55]
    (.letOp (n := 60) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (leaR64Effect (π.pc code 108) 10 (.sib 7 (some 0) 3 (.d8 0x10))) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 55]
    (.letOp (n := 61) (.out (π.pc code 109) (movR64R64Effect (π.pc code 109) 0 10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 10] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (movR64R64Effect (π.pc code 109) 0 10) (Reg.operands [.gpr 10] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 110) (leaR64Effect (π.pc code 110) 6 (.sib 10 (some 11) 2 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 10, .gpr 11] []) (.reg (.gpr 6))) #v[59, 57]
    (.letOp (n := 64) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (leaR64Effect (π.pc code 110) 6 (.sib 10 (some 11) 2 .none)) (Reg.operands [.gpr 10, .gpr 11] [])) #v[59, 57]
    (.terminate (.br ⟨.local 38, RegMap.args [(0, 61), (1, 1), (3, 3), (4, 4), (5, 5), (6, 63), (7, 7), (8, 8), (9, 9), (10, 59), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 103) (xorR32R32Effect (π.pc code 103) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (xorR32R32Effect (π.pc code 103) 3 14 14) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 104) (testR64R64Effect (π.pc code 104) 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[7, 7]
    (.letOp (n := 58) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (testR64R64Effect (π.pc code 104) 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 34, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 36, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 101) (movR32Imm32Effect (π.pc code 101) 5 2 0x27) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (movR32Imm32Effect (π.pc code 101) 5 2 0x27) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 51, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (movR32M32Effect (π.pc code 100) 14 (.base 6 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 100) (ForAllInputs (DataLoadPre (π.pc code 100) (fun s => AddrMode.addr (.base 6 (.d8 0x4)) s ((π.pc code 100) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 100) 14 (.base 6 (.d8 0x4))) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 34, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (testR64R64Effect (π.pc code 96) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (testR64R64Effect (π.pc code 96) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 57) (.out (π.pc code 97) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 97) 4 8 3)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 8))) #v[8, 3, 55]
    (.letOp (n := 58) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 97) 4 8 3)) (Reg.operands [.gpr 8, .gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[8, 3, 55]
    (.letOp (n := 59) (.out (π.pc code 98) (testR64R64Effect (π.pc code 98) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 60) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (testR64R64Effect (π.pc code 98) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 35, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 33, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 94) (testR64R64Effect (π.pc code 94) 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 56) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (testR64R64Effect (π.pc code 94) 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 32, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 92) (testR64R64Effect (π.pc code 92) 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (testR64R64Effect (π.pc code 92) 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 31, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 90) (movR64R64Effect (π.pc code 90) 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2] []) (.reg (.gpr 8))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movR64R64Effect (π.pc code 90) 8 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (movR64R64Effect (π.pc code 88) 13 2) (EffectPart.reads (.reg (.gpr 13)) [.gpr 2] []) (.reg (.gpr 13))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (movR64R64Effect (π.pc code 88) 13 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 86) (movR64R64Effect (π.pc code 86) 5 2) (EffectPart.reads (.reg (.gpr 5)) [.gpr 2] []) (.reg (.gpr 5))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (movR64R64Effect (π.pc code 86) 5 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (movR64R64Effect (π.pc code 84) 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR64R64Effect (π.pc code 84) 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (cmpR64Imm8Effect (π.pc code 81) 3 0x4) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (cmpR64Imm8Effect (π.pc code 81) 3 0x4) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 82) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 82) 4 6 2)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 6))) #v[6, 2, 55]
    (.letOp (n := 58) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 82) 4 6 2)) (Reg.operands [.gpr 6, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[6, 2, 55]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (cmpR64Imm8Effect (π.pc code 79) 3 0x6) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (cmpR64Imm8Effect (π.pc code 79) 3 0x6) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (cmpR64Imm8Effect (π.pc code 77) 3 0x5) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (cmpR64Imm8Effect (π.pc code 77) 3 0x5) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b22 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 7)) #v[16, 19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 17, RegMap.args (entryMap (live 22)) 56⟩ ⟨.local 23, RegMap.args (entryMap (live 22)) 56⟩))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (movR64M64Effect (π.pc code 72) 2 (.base 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 72) (ForAllInputs (DataLoadPre (π.pc code 72) (fun s => AddrMode.addr (.base 0 (.d8 0x8)) s ((π.pc code 72) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 72) 2 (.base 0 (.d8 0x8))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 73) (addR64R64Effect (π.pc code 73) 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 12] []) (.reg (.gpr 2))) #v[55, 12]
    (.letOp (n := 58) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (addR64R64Effect (π.pc code 73) 2 12) (Reg.operands [.gpr 2, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 59) (.out (π.pc code 74) (cmpR64Imm32Effect (π.pc code 74) 3 0x6ffffef5) (EffectPart.reads (.flag .CF) [.gpr 3] []) (.flag .CF)) #v[3]
    (.letOp (n := 60) (.out (π.pc code 74) (cmpR64Imm32Effect (π.pc code 74) 3 0x6ffffef5) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (cmpR64Imm32Effect (π.pc code 74) 3 0x6ffffef5) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (movR64M64Effect (π.pc code 69) 3 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 69) (ForAllInputs (DataLoadPre (π.pc code 69) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 69) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 69) 3 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 70) (testR64R64Effect (π.pc code 70) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (testR64R64Effect (π.pc code 70) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (addR64Imm8Effect (π.pc code 68) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (addR64Imm8Effect (π.pc code 68) 0 0x10) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (cmpR64Imm32Effect (π.pc code 66) 3 0x6ffffffc) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (cmpR64Imm32Effect (π.pc code 66) 3 0x6ffffffc) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 67) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 67) 4 1 2)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 1))) #v[1, 2, 55]
    (.letOp (n := 58) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (atFlags (condHolds 4) (cmovR64R64Effect (π.pc code 67) 4 1 2)) (Reg.operands [.gpr 1, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[1, 2, 55]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (cmpR64Imm32Effect (π.pc code 64) 3 0x6ffffff0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (cmpR64Imm32Effect (π.pc code 64) 3 0x6ffffff0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (xorR32R32Effect (π.pc code 57) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (xorR32R32Effect (π.pc code 57) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 58) (xorR32R32Effect (π.pc code 58) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (xorR32R32Effect (π.pc code 58) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 59) (xorR32R32Effect (π.pc code 59) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (xorR32R32Effect (π.pc code 59) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 60) (xorR32R32Effect (π.pc code 60) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (xorR32R32Effect (π.pc code 60) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 61) (xorR32R32Effect (π.pc code 61) 3 13 13) (EffectPart.reads (.reg (.gpr 13)) [] []) (.reg (.gpr 13))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (xorR32R32Effect (π.pc code 61) 3 13 13) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 62) (xorR32R32Effect (π.pc code 62) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (xorR32R32Effect (π.pc code 62) 2 5 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 0), (1, 55), (2, 2), (4, 4), (5, 65), (6, 61), (7, 59), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (cmpR64Imm8Effect (π.pc code 55) 12 0xff) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (cmpR64Imm8Effect (π.pc code 55) 12 0xff) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (testR64R64Effect (π.pc code 53) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (testR64R64Effect (π.pc code 53) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (movR64M64Effect (π.pc code 50) 0 (.base 2 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 50) (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.base 2 (.d8 0x8)) s ((π.pc code 50) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 50) 0 (.base 2 (.d8 0x8))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 51) (addR64R64Effect (π.pc code 51) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[55, 7]
    (.letOp (n := 58) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (addR64R64Effect (π.pc code 51) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (cmpR32Imm8Effect (π.pc code 48) 3 6 0x2) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (cmpR32Imm8Effect (π.pc code 48) 3 6 0x2) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movR32M32LowEffect (π.pc code 45) 6 (.base 2 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 45) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 45) 6 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 46) (cmpR32Imm8Effect (π.pc code 46) 3 6 0x1) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (cmpR32Imm8Effect (π.pc code 46) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (cmpR64R64Effect (π.pc code 43) 8 1) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 1] []) (.flag .ZF)) #v[8, 1]
    (.letOp (n := 56) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (cmpR64R64Effect (π.pc code 43) 8 1) (Reg.operands [.gpr 8, .gpr 1] [])) #v[8, 1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movzxR32M16Effect (π.pc code 40) 4 6 (.base 7 (.d8 0x36))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.base 7 (.d8 0x36)) s ((π.pc code 40) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 40) 4 6 (.base 7 (.d8 0x36))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 41) (addR64Imm8Effect (π.pc code 41) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (addR64Imm8Effect (π.pc code 41) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 42) (addR64R64Effect (π.pc code 42) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 6] []) (.reg (.gpr 2))) #v[2, 55]
    (.letOp (n := 60) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (addR64R64Effect (π.pc code 42) 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[2, 55]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 0), (1, 57), (2, 59), (4, 4), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64M64Effect (π.pc code 37) 12 (.base 2 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 2] []) (.reg (.gpr 12))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.base 2 (.d8 0x8)) s ((π.pc code 37) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 37) 12 (.base 2 (.d8 0x8))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 38) (addR64R64Effect (π.pc code 38) 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 7] []) (.reg (.gpr 12))) #v[55, 7]
    (.letOp (n := 58) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (addR64R64Effect (π.pc code 38) 12 7) (Reg.operands [.gpr 12, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 59) (.out (π.pc code 39) (subR64M64Effect (π.pc code 39) 12 (.base 2 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 2] []) (.reg (.gpr 12))) #v[57, 2]
    (.letOp (n := 60) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.base 2 (.d8 0x10)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 39) 12 (.base 2 (.d8 0x10))) (Reg.operands [.gpr 12, .gpr 2] [])) #v[57, 2]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movR64M64Effect (π.pc code 30) 2 (.base 7 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 30) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 30) 2 (.base 7 (.d8 0x20))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 31) (movzxR32M16Effect (π.pc code 31) 5 8 (.base 7 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 31) (ForAllInputs (DataLoadPre (π.pc code 31) (fun s => AddrMode.addr (.base 7 (.d8 0x38)) s ((π.pc code 31) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 31) 5 8 (.base 7 (.d8 0x38))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 32) (xorR32R32Effect (π.pc code 32) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (xorR32R32Effect (π.pc code 32) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 33) (xorR32R32Effect (π.pc code 33) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (xorR32R32Effect (π.pc code 33) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 34) (movR64Imm32Effect (π.pc code 34) 12 0xffffffff) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR64Imm32Effect (π.pc code 34) 12 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 35) (addR64R64Effect (π.pc code 35) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7] []) (.reg (.gpr 2))) #v[55, 7]
    (.letOp (n := 66) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (addR64R64Effect (π.pc code 35) 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[55, 7]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 59), (1, 61), (2, 65), (4, 4), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 63), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (movR64M64Effect (π.pc code 27) 7 (.sib 1 (some 0) 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1, .gpr 0] []) (.reg (.gpr 7))) #v[1, 0]
    (.letOp (n := 56) (.exec (π.pc code 27) (ForAllInputs (DataLoadPre (π.pc code 27) (fun s => AddrMode.addr (.sib 1 (some 0) 3 (.d8 0x8)) s ((π.pc code 27) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 27) 7 (.sib 1 (some 0) 3 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 0]
    (.letOp (n := 57) (.out (π.pc code 28) (testR64R64Effect (π.pc code 28) 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (testR64R64Effect (π.pc code 28) 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (addR64Imm8Effect (π.pc code 19) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (addR64Imm8Effect (π.pc code 19) 4 0x28) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 20) (popR64Effect (π.pc code 20) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 20) (popR64Effect (π.pc code 20) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 20) (ForAllInputs (DataPopPre (π.pc code 20))) (popR64Effect (π.pc code 20) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 21) (popR64Effect (π.pc code 21) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 21) (popR64Effect (π.pc code 21) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 21) (ForAllInputs (DataPopPre (π.pc code 21))) (popR64Effect (π.pc code 21) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 22) (popR64Effect (π.pc code 22) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 22) (popR64Effect (π.pc code 22) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 22) (ForAllInputs (DataPopPre (π.pc code 22))) (popR64Effect (π.pc code 22) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 23) (popR64Effect (π.pc code 23) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 23) (popR64Effect (π.pc code 23) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 23) (ForAllInputs (DataPopPre (π.pc code 23))) (popR64Effect (π.pc code 23) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 24) (popR64Effect (π.pc code 24) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 24) (popR64Effect (π.pc code 24) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 24) (ForAllInputs (DataPopPre (π.pc code 24))) (popR64Effect (π.pc code 24) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 25) (popR64Effect (π.pc code 25) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 25) (popR64Effect (π.pc code 25) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 25) (ForAllInputs (DataPopPre (π.pc code 25))) (popR64Effect (π.pc code 25) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 26) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 26) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 26) (ForAllInputs (DataRetPre (π.pc code 26))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (xorR32R32Effect (π.pc code 18) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (xorR32R32Effect (π.pc code 18) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (testR64R64Effect (π.pc code 16) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (testR64R64Effect (π.pc code 16) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movR64M64Effect (π.pc code 13) 2 (.sib 1 (some 0) 3 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1, .gpr 0] []) (.reg (.gpr 2))) #v[1, 0]
    (.letOp (n := 56) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.sib 1 (some 0) 3 .none) s ((π.pc code 13) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 13) 2 (.sib 1 (some 0) 3 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 0]
    (.letOp (n := 57) (.out (π.pc code 14) (cmpR64Imm8Effect (π.pc code 14) 2 0x21) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (cmpR64Imm8Effect (π.pc code 14) 2 0x21) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (addR64Imm8Effect (π.pc code 12) 0 0x2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (addR64Imm8Effect (π.pc code 12) 0 0x2) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 55), (1, 1), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (xorR32R32Effect (π.pc code 1) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (xorR32R32Effect (π.pc code 1) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 15 6) (EffectPart.reads (.reg (.gpr 15)) [.gpr 6] []) (.reg (.gpr 15))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 15 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[61, 13]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[61, 13]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[63, 12]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[63, 12]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 71) (.out (π.pc code 8) (subR64Imm8Effect (π.pc code 8) 4 0x28) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (subR64Imm8Effect (π.pc code 8) 4 0x28) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 9) (movR64M64Effect (π.pc code 9) 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 9) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 9) 1 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 75) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 10) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 10) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 7, .gpr 4] [])) #v[7, 71]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 57), (1, 73), (3, 3), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 76⟩))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) .nil .nil)
    (.node (b47 π) .nil .nil)) (.node (b23 π) (.node (b39 π) .nil .nil) (.node
    (b55 π) .nil .nil))) (.node (b11 π) (.node (b19 π) (.node (b35 π) .nil .nil) (.node
    (b51 π) .nil .nil)) (.node (b27 π) (.node (b43 π) .nil .nil) .nil))) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) (.node (b33 π) .nil .nil) (.node (b49 π) .nil .nil)) (.node (b25 π)
    (.node (b41 π) .nil .nil) (.node (b57 π) .nil .nil))) (.node (b13 π) (.node (b21 π) (.node
    (b37 π) .nil .nil) (.node (b53 π) .nil .nil)) (.node (b29 π) (.node
    (b45 π) .nil .nil) .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node
    (b32 π) .nil .nil) (.node (b48 π) .nil .nil)) (.node (b24 π) (.node (b40 π) .nil .nil) (.node
    (b56 π) .nil .nil))) (.node (b12 π) (.node (b20 π) (.node (b36 π) .nil .nil) (.node
    (b52 π) .nil .nil)) (.node (b28 π) (.node (b44 π) .nil .nil) .nil))) (.node (b6 π) (.node
    (b10 π) (.node (b18 π) (.node (b34 π) .nil .nil) (.node (b50 π) .nil .nil)) (.node (b26 π)
    (.node (b42 π) .nil .nil) (.node (b58 π) .nil .nil))) (.node (b14 π) (.node (b22 π) (.node
    (b38 π) .nil .nil) (.node (b54 π) .nil .nil)) (.node (b30 π) (.node (b46 π) .nil .nil) .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__vdsosym", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40e440 : Nat := 0
noncomputable abbrev block_0x40e480 : Nat := 1
noncomputable abbrev block_0x40e484 : Nat := 2
noncomputable abbrev block_0x40e48e : Nat := 3
noncomputable abbrev block_0x40e493 : Nat := 4
noncomputable abbrev block_0x40e495 : Nat := 5
noncomputable abbrev block_0x40e4a4 : Nat := 6
noncomputable abbrev block_0x40e4ae : Nat := 7
noncomputable abbrev block_0x40e500 : Nat := 8
noncomputable abbrev block_0x40e50b : Nat := 9
noncomputable abbrev block_0x40e516 : Nat := 10
noncomputable abbrev block_0x40e51b : Nat := 11
noncomputable abbrev block_0x40e522 : Nat := 12
noncomputable abbrev block_0x40e527 : Nat := 13
noncomputable abbrev block_0x40e530 : Nat := 14
noncomputable abbrev block_0x40e539 : Nat := 15
noncomputable abbrev block_0x40e543 : Nat := 16
noncomputable abbrev block_0x40e553 : Nat := 17
noncomputable abbrev block_0x40e55c : Nat := 18
noncomputable abbrev block_0x40e567 : Nat := 19
noncomputable abbrev block_0x40e56b : Nat := 20
noncomputable abbrev block_0x40e573 : Nat := 21
noncomputable abbrev block_0x40e583 : Nat := 22
noncomputable abbrev block_0x40e585 : Nat := 23
noncomputable abbrev block_0x40e58b : Nat := 24
noncomputable abbrev block_0x40e591 : Nat := 25
noncomputable abbrev block_0x40e59b : Nat := 26
noncomputable abbrev block_0x40e5a0 : Nat := 27
noncomputable abbrev block_0x40e5a5 : Nat := 28
noncomputable abbrev block_0x40e5aa : Nat := 29
noncomputable abbrev block_0x40e5af : Nat := 30
noncomputable abbrev block_0x40e5b8 : Nat := 31
noncomputable abbrev block_0x40e5c1 : Nat := 32
noncomputable abbrev block_0x40e5cd : Nat := 33
noncomputable abbrev block_0x40e5d1 : Nat := 34
noncomputable abbrev block_0x40e5db : Nat := 35
noncomputable abbrev block_0x40e5e3 : Nat := 36
noncomputable abbrev block_0x40e600 : Nat := 37
noncomputable abbrev block_0x40e60d : Nat := 38
noncomputable abbrev block_0x40e612 : Nat := 39
noncomputable abbrev block_0x40e617 : Nat := 40
noncomputable abbrev block_0x40e630 : Nat := 41
noncomputable abbrev block_0x40e63c : Nat := 42
noncomputable abbrev block_0x40e640 : Nat := 43
noncomputable abbrev block_0x40e647 : Nat := 44
noncomputable abbrev block_0x40e64a : Nat := 45
noncomputable abbrev block_0x40e650 : Nat := 46
noncomputable abbrev block_0x40e65c : Nat := 47
noncomputable abbrev block_0x40e679 : Nat := 48
noncomputable abbrev block_0x40e68c : Nat := 49
noncomputable abbrev block_0x40e6a0 : Nat := 50
noncomputable abbrev block_0x40e6a8 : Nat := 51
noncomputable abbrev block_0x40e6b1 : Nat := 52
noncomputable abbrev block_0x40e6c0 : Nat := 53
noncomputable abbrev block_0x40e6cd : Nat := 54
noncomputable abbrev block_0x40e6d5 : Nat := 55
noncomputable abbrev block_0x40e6ee : Nat := 56
noncomputable abbrev block_0x40e701 : Nat := 57
noncomputable abbrev block_0x40e706 : Nat := 58

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 59 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 59 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__vdsosym
