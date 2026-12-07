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
import X86Proofs.Lift.Generated.Footprints.Comisd
import X86Proofs.Lift.Generated.Footprints.Cvtsd2ss
import X86Proofs.Lift.Generated.Footprints.Cvtsi2sd
import X86Proofs.Lift.Generated.Footprints.Cvtss2sd
import X86Proofs.Lift.Generated.Footprints.Divss
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sar
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorps
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.powf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x66, 0x0F, 0x7E, 0xC0, 0x66, 0x0F, 0x7E, 0xCA, 0x0F, 0x28, 0xD9, 0x8D, 0x0C, 0x12, 0x8D, 0xB8,
    0x00, 0x00, 0x80, 0xFF, 0x8D, 0x71, 0xFF, 0x81, 0xFF, 0xFF, 0xFF, 0xFF, 0x7E, 0x0F, 0x87, 0x44,
    0x01, 0x00, 0x00, 0x31, 0xFF, 0x81, 0xFE, 0xFE, 0xFF, 0xFF, 0xFE, 0x0F, 0x87, 0xC3, 0x01, 0x00,
    0x00, 0x8D, 0x90, 0x00, 0x00, 0xCD, 0xC0, 0x66, 0x0F, 0xEF, 0xD2, 0x48, 0x8D, 0x35, 0x00, 0x00,
    0x00, 0x00, 0xF2, 0x0F, 0x10, 0x2D, 0x00, 0x00, 0x00, 0x00, 0x89, 0xD1, 0x81, 0xE2, 0x00, 0x00,
    0x80, 0xFF, 0x66, 0x0F, 0xEF, 0xE4, 0xF3, 0x0F, 0x5A, 0xDB, 0xC1, 0xE9, 0x13, 0x29, 0xD0, 0xF2,
    0x0F, 0x10, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC1, 0xFA, 0x17, 0x83, 0xE1, 0x0F, 0xF2, 0x0F, 0x2A,
    0xE2, 0x66, 0x0F, 0x6E, 0xF8, 0x48, 0xC1, 0xE1, 0x04, 0xF3, 0x0F, 0x5A, 0xD7, 0x48, 0x01, 0xF1,
    0xF2, 0x0F, 0x59, 0x11, 0xF2, 0x0F, 0x58, 0x61, 0x08, 0xF2, 0x0F, 0x5C, 0xD5, 0xF2, 0x0F, 0x59,
    0xC2, 0x66, 0x0F, 0x28, 0xF2, 0xF2, 0x0F, 0x59, 0xF2, 0xF2, 0x0F, 0x58, 0xE0, 0xF2, 0x0F, 0x10,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x28, 0xCE, 0xF2, 0x0F, 0x59, 0xCE, 0xF2, 0x0F, 0x59,
    0xC2, 0xF2, 0x0F, 0x58, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x59, 0x15, 0x00, 0x00, 0x00,
    0x00, 0xF2, 0x0F, 0x59, 0xC1, 0xF2, 0x0F, 0x10, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x58,
    0xCA, 0xF2, 0x0F, 0x59, 0xCE, 0xF2, 0x0F, 0x58, 0xCC, 0xF2, 0x0F, 0x58, 0xC8, 0xF2, 0x0F, 0x59,
    0xCB, 0x66, 0x48, 0x0F, 0x7E, 0xC8, 0x48, 0xC1, 0xE8, 0x2F, 0x66, 0x3D, 0xBE, 0x80, 0x0F, 0x87,
    0xC0, 0x01, 0x00, 0x00, 0xF2, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x28, 0xC1,
    0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x58, 0xC2, 0x66, 0x48, 0x0F, 0x7E, 0xC0,
    0xF2, 0x0F, 0x5C, 0xC2, 0xF2, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC1, 0x48,
    0x01, 0xF8, 0x83, 0xE1, 0x1F, 0x48, 0xC1, 0xE0, 0x2F, 0xF2, 0x0F, 0x5C, 0xC8, 0xF2, 0x0F, 0x10,
    0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x03, 0x04, 0xCA, 0x66, 0x48, 0x0F, 0x6E, 0xF8, 0xF2, 0x0F,
    0x59, 0xD1, 0xF2, 0x0F, 0x59, 0xC1, 0xF2, 0x0F, 0x59, 0xC9, 0xF2, 0x0F, 0x58, 0x05, 0x00, 0x00,
    0x00, 0x00, 0xF2, 0x0F, 0x58, 0xD5, 0xF2, 0x0F, 0x59, 0xC1, 0xF2, 0x0F, 0x58, 0xC2, 0xF2, 0x0F,
    0x59, 0xC7, 0xF2, 0x0F, 0x5A, 0xC0, 0xC3, 0x81, 0xFE, 0xFE, 0xFF, 0xFF, 0xFE, 0x77, 0x40, 0x8D,
    0x4C, 0x00, 0xFF, 0x81, 0xF9, 0xFE, 0xFF, 0xFF, 0xFE, 0x0F, 0x87, 0x97, 0x00, 0x00, 0x00, 0x31,
    0xFF, 0x85, 0xC0, 0x0F, 0x88, 0xE5, 0x00, 0x00, 0x00, 0x3D, 0xFF, 0xFF, 0x7F, 0x00, 0x0F, 0x87,
    0x9D, 0xFE, 0xFF, 0xFF, 0xF3, 0x0F, 0x59, 0x05, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x7E, 0xC0,
    0x25, 0xFF, 0xFF, 0xFF, 0x7F, 0x2D, 0x00, 0x00, 0x80, 0x0B, 0xE9, 0x82, 0xFE, 0xFF, 0xFF, 0x85,
    0xC9, 0x0F, 0x84, 0x23, 0x01, 0x00, 0x00, 0x01, 0xC0, 0x3D, 0x00, 0x00, 0x00, 0xFF, 0x77, 0x51,
    0x81, 0xF9, 0x00, 0x00, 0x00, 0xFF, 0x75, 0x49, 0xF3, 0x0F, 0x10, 0x05, 0x00, 0x00, 0x00, 0x00,
    0x3D, 0x00, 0x00, 0x00, 0x7F, 0x74, 0x4B, 0x3D, 0xFF, 0xFF, 0xFF, 0x7E, 0xF7, 0xD2, 0x66, 0x0F,
    0xEF, 0xC0, 0x0F, 0x97, 0xC0, 0xC1, 0xEA, 0x1F, 0x38, 0xD0, 0x75, 0x36, 0xF3, 0x0F, 0x59, 0xDB,
    0x0F, 0x28, 0xC3, 0xC3, 0x3D, 0x00, 0x00, 0x80, 0x3F, 0x0F, 0x84, 0xDB, 0x00, 0x00, 0x00, 0x85,
    0xC9, 0x0F, 0x84, 0xD3, 0x00, 0x00, 0x00, 0x01, 0xC0, 0x81, 0xF9, 0x00, 0x00, 0x00, 0xFF, 0x74,
    0xC6, 0xF3, 0x0F, 0x58, 0xC3, 0xC3, 0xF3, 0x0F, 0x59, 0xC0, 0x85, 0xC0, 0x78, 0x05, 0x85, 0xD2,
    0x78, 0x33, 0xC3, 0x89, 0xD0, 0xC1, 0xE8, 0x17, 0x0F, 0xB6, 0xC0, 0x8D, 0x48, 0x81, 0x83, 0xF9,
    0x17, 0x77, 0xEB, 0xB9, 0x96, 0x00, 0x00, 0x00, 0x29, 0xC1, 0xB8, 0x01, 0x00, 0x00, 0x00, 0xD3,
    0xE0, 0x8D, 0x48, 0xFF, 0x85, 0xD1, 0x75, 0xD6, 0x85, 0xD0, 0x74, 0xD2, 0x0F, 0x57, 0x05, 0x00,
    0x00, 0x00, 0x00, 0xEB, 0xC9, 0xF3, 0x0F, 0x10, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x5E,
    0xC8, 0xF3, 0x0F, 0x11, 0x4C, 0x24, 0xF4, 0xF3, 0x0F, 0x10, 0x44, 0x24, 0xF4, 0xC3, 0x89, 0xD1,
    0xC1, 0xE9, 0x17, 0x0F, 0xB6, 0xF1, 0x80, 0xF9, 0x7E, 0x76, 0x34, 0x81, 0xFE, 0x96, 0x00, 0x00,
    0x00, 0x77, 0x22, 0xB9, 0x96, 0x00, 0x00, 0x00, 0x29, 0xF1, 0xBE, 0x01, 0x00, 0x00, 0x00, 0xD3,
    0xE6, 0x89, 0xF1, 0x8D, 0x76, 0xFF, 0x85, 0xD6, 0x75, 0x15, 0x31, 0xFF, 0x85, 0xD1, 0x40, 0x0F,
    0x95, 0xC7, 0xC1, 0xE7, 0x10, 0x25, 0xFF, 0xFF, 0xFF, 0x7F, 0xE9, 0xDA, 0xFE, 0xFF, 0xFF, 0xE9,
    0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x2F, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x77, 0x17, 0xF2, 0x0F,
    0x10, 0x05, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x2F, 0xC1, 0x0F, 0x82, 0x24, 0xFE, 0xFF, 0xFF,
    0xE9, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x10, 0x05, 0x00, 0x00,
    0x00, 0x00, 0xC3]
  instrs := [(0x0, 4), (0x4, 4), (0x8, 3), (0xb, 3), (0xe, 6), (0x14, 3), (0x17, 6), (0x1d, 6),
    (0x23, 2), (0x25, 6), (0x2b, 6), (0x31, 6), (0x37, 4), (0x3b, 7), (0x42, 8), (0x4a, 2),
    (0x4c, 6), (0x52, 4), (0x56, 4), (0x5a, 3), (0x5d, 2), (0x5f, 8), (0x67, 3), (0x6a, 3),
    (0x6d, 4), (0x71, 4), (0x75, 4), (0x79, 4), (0x7d, 3), (0x80, 4), (0x84, 5), (0x89, 4),
    (0x8d, 4), (0x91, 4), (0x95, 4), (0x99, 4), (0x9d, 8), (0xa5, 4), (0xa9, 4), (0xad, 4),
    (0xb1, 8), (0xb9, 8), (0xc1, 4), (0xc5, 8), (0xcd, 4), (0xd1, 4), (0xd5, 4), (0xd9, 4),
    (0xdd, 4), (0xe1, 5), (0xe6, 4), (0xea, 4), (0xee, 6), (0xf4, 8), (0xfc, 4), (0x100, 7),
    (0x107, 4), (0x10b, 5), (0x110, 4), (0x114, 8), (0x11c, 3), (0x11f, 3), (0x122, 3), (0x125, 4),
    (0x129, 4), (0x12d, 8), (0x135, 4), (0x139, 5), (0x13e, 4), (0x142, 4), (0x146, 4), (0x14a, 8),
    (0x152, 4), (0x156, 4), (0x15a, 4), (0x15e, 4), (0x162, 4), (0x166, 1), (0x167, 6), (0x16d, 2),
    (0x16f, 4), (0x173, 6), (0x179, 6), (0x17f, 2), (0x181, 2), (0x183, 6), (0x189, 5), (0x18e, 6),
    (0x194, 8), (0x19c, 4), (0x1a0, 5), (0x1a5, 5), (0x1aa, 5), (0x1af, 2), (0x1b1, 6), (0x1b7, 2),
    (0x1b9, 5), (0x1be, 2), (0x1c0, 6), (0x1c6, 2), (0x1c8, 8), (0x1d0, 5), (0x1d5, 2), (0x1d7, 5),
    (0x1dc, 2), (0x1de, 4), (0x1e2, 3), (0x1e5, 3), (0x1e8, 2), (0x1ea, 2), (0x1ec, 4), (0x1f0, 3),
    (0x1f3, 1), (0x1f4, 5), (0x1f9, 6), (0x1ff, 2), (0x201, 6), (0x207, 2), (0x209, 6), (0x20f, 2),
    (0x211, 4), (0x215, 1), (0x216, 4), (0x21a, 2), (0x21c, 2), (0x21e, 2), (0x220, 2), (0x222, 1),
    (0x223, 2), (0x225, 3), (0x228, 3), (0x22b, 3), (0x22e, 3), (0x231, 2), (0x233, 5), (0x238, 2),
    (0x23a, 5), (0x23f, 2), (0x241, 3), (0x244, 2), (0x246, 2), (0x248, 2), (0x24a, 2), (0x24c, 7),
    (0x253, 2), (0x255, 8), (0x25d, 4), (0x261, 6), (0x267, 6), (0x26d, 1), (0x26e, 2), (0x270, 3),
    (0x273, 3), (0x276, 3), (0x279, 2), (0x27b, 6), (0x281, 2), (0x283, 5), (0x288, 2), (0x28a, 5),
    (0x28f, 2), (0x291, 2), (0x293, 3), (0x296, 2), (0x298, 2), (0x29a, 2), (0x29c, 2), (0x29e, 4),
    (0x2a2, 3), (0x2a5, 5), (0x2aa, 5), (0x2af, 5), (0x2b4, 8), (0x2bc, 2), (0x2be, 8), (0x2c6, 4),
    (0x2ca, 6), (0x2d0, 5), (0x2d5, 5), (0x2da, 8), (0x2e2, 1)]
  relocs := [⟨0x3e, .pc32, "__powf_log2_data", (-4)⟩, ⟨0x46, .pc32, ".rodata", 1972⟩,
    ⟨0x63, .pc32, "__powf_log2_data", 284⟩, ⟨0xa1, .pc32, "__powf_log2_data", 252⟩,
    ⟨0xb5, .pc32, "__powf_log2_data", 260⟩, ⟨0xbd, .pc32, "__powf_log2_data", 268⟩,
    ⟨0xc9, .pc32, "__powf_log2_data", 276⟩, ⟨0xf8, .pc32, "__exp2f_data", 252⟩,
    ⟨0x103, .pc32, "__exp2f_data", (-4)⟩, ⟨0x118, .pc32, "__exp2f_data", 276⟩,
    ⟨0x131, .pc32, "__exp2f_data", 260⟩, ⟨0x14e, .pc32, "__exp2f_data", 268⟩,
    ⟨0x198, .pc32, ".rodata", 1884⟩, ⟨0x1cc, .pc32, ".rodata", 1880⟩,
    ⟨0x24f, .pc32, ".rodata", 1180⟩, ⟨0x259, .pc32, ".rodata", 1880⟩,
    ⟨0x2b0, .plt32, "__math_invalidf", (-4)⟩, ⟨0x2b8, .pc32, ".rodata", 1980⟩,
    ⟨0x2c2, .pc32, ".rodata", 1988⟩, ⟨0x2d1, .plt32, "__math_uflowf", (-4)⟩,
    ⟨0x2d6, .plt32, "__math_oflowf", (-4)⟩, ⟨0x2de, .pc32, ".rodata", 1880⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xb (.node 0x1d (.node 0x4a (.node 0x89 (.node 0x125
    (.node 0x222 .nil .nil) .nil) (.node 0x1b7 (.node 0x28a .nil .nil) .nil)) (.node 0xd9
    (.node 0x16d (.node 0x24c .nil .nil) .nil) (.node 0x1f0 (.node 0x2c6 .nil .nil) .nil)))
    (.node 0x6a (.node 0xad (.node 0x14a (.node 0x238 .nil .nil) .nil) (.node 0x1d7
    (.node 0x29e .nil .nil) .nil)) (.node 0x100 (.node 0x18e (.node 0x270 .nil .nil) .nil)
    (.node 0x20f .nil .nil)))) (.node 0x31 (.node 0x5a (.node 0x99 (.node 0x139
    (.node 0x22b .nil .nil) .nil) (.node 0x1c6 (.node 0x296 .nil .nil) .nil)) (.node 0xea
    (.node 0x17f (.node 0x261 .nil .nil) .nil) (.node 0x1ff (.node 0x2da .nil .nil) .nil)))
    (.node 0x79 (.node 0xc5 (.node 0x15e (.node 0x244 .nil .nil) .nil) (.node 0x1e5
    (.node 0x2af .nil .nil) .nil)) (.node 0x114 (.node 0x1a5 (.node 0x27b .nil .nil) .nil)
    (.node 0x21a .nil .nil))))) (.node 0x14 (.node 0x25 (.node 0x52 (.node 0x91 (.node 0x12d
    (.node 0x225 .nil .nil) .nil) (.node 0x1be (.node 0x291 .nil .nil) .nil)) (.node 0xe1
    (.node 0x173 (.node 0x255 .nil .nil) .nil) (.node 0x1f4 (.node 0x2d0 .nil .nil) .nil)))
    (.node 0x71 (.node 0xb9 (.node 0x156 (.node 0x23f .nil .nil) .nil) (.node 0x1de
    (.node 0x2a5 .nil .nil) .nil)) (.node 0x10b (.node 0x19c (.node 0x276 .nil .nil) .nil)
    (.node 0x215 .nil .nil)))) (.node 0x3b (.node 0x5f (.node 0xa5 (.node 0x142
    (.node 0x231 .nil .nil) .nil) (.node 0x1d0 (.node 0x29a .nil .nil) .nil)) (.node 0xf4
    (.node 0x183 (.node 0x26d .nil .nil) .nil) (.node 0x207 .nil .nil))) (.node 0x80 (.node 0xd1
    (.node 0x166 (.node 0x248 .nil .nil) .nil) (.node 0x1ea (.node 0x2bc .nil .nil) .nil))
    (.node 0x11f (.node 0x1af (.node 0x283 .nil .nil) .nil) (.node 0x21e .nil .nil))))))
    (.node 0x8 (.node 0xe (.node 0x23 (.node 0x4c (.node 0x8d (.node 0x129
    (.node 0x223 .nil .nil) .nil) (.node 0x1b9 (.node 0x28f .nil .nil) .nil)) (.node 0xdd
    (.node 0x16f (.node 0x253 .nil .nil) .nil) (.node 0x1f3 (.node 0x2ca .nil .nil) .nil)))
    (.node 0x6d (.node 0xb1 (.node 0x152 (.node 0x23a .nil .nil) .nil) (.node 0x1dc
    (.node 0x2a2 .nil .nil) .nil)) (.node 0x107 (.node 0x194 (.node 0x273 .nil .nil) .nil)
    (.node 0x211 .nil .nil)))) (.node 0x37 (.node 0x5d (.node 0x9d (.node 0x13e
    (.node 0x22e .nil .nil) .nil) (.node 0x1c8 (.node 0x298 .nil .nil) .nil)) (.node 0xee
    (.node 0x181 (.node 0x267 .nil .nil) .nil) (.node 0x201 (.node 0x2e2 .nil .nil) .nil)))
    (.node 0x7d (.node 0xcd (.node 0x162 (.node 0x246 .nil .nil) .nil) (.node 0x1e8
    (.node 0x2b4 .nil .nil) .nil)) (.node 0x11c (.node 0x1aa (.node 0x281 .nil .nil) .nil)
    (.node 0x21c .nil .nil))))) (.node 0x17 (.node 0x2b (.node 0x56 (.node 0x95 (.node 0x135
    (.node 0x228 .nil .nil) .nil) (.node 0x1c0 (.node 0x293 .nil .nil) .nil)) (.node 0xe6
    (.node 0x179 (.node 0x25d .nil .nil) .nil) (.node 0x1f9 (.node 0x2d5 .nil .nil) .nil)))
    (.node 0x75 (.node 0xc1 (.node 0x15a (.node 0x241 .nil .nil) .nil) (.node 0x1e2
    (.node 0x2aa .nil .nil) .nil)) (.node 0x110 (.node 0x1a0 (.node 0x279 .nil .nil) .nil)
    (.node 0x216 .nil .nil)))) (.node 0x42 (.node 0x67 (.node 0xa9 (.node 0x146
    (.node 0x233 .nil .nil) .nil) (.node 0x1d5 (.node 0x29c .nil .nil) .nil)) (.node 0xfc
    (.node 0x189 (.node 0x26e .nil .nil) .nil) (.node 0x209 .nil .nil))) (.node 0x84 (.node 0xd5
    (.node 0x167 (.node 0x24a .nil .nil) .nil) (.node 0x1ec (.node 0x2be .nil .nil) .nil))
    (.node 0x122 (.node 0x1b1 (.node 0x288 .nil .nil) .nil) (.node 0x220 .nil .nil)))))))
  firsts := (.node 0x0 (.node 0x8 (.node 0x19 (.node 0x4e (.node 0x64 (.node 0x9b .nil .nil) .nil)
    (.node 0x7d (.node 0xb2 .nil .nil) .nil)) (.node 0x58 (.node 0x73 (.node 0xab .nil .nil) .nil)
    (.node 0x8d .nil .nil))) (.node 0x35 (.node 0x53 (.node 0x6e (.node 0xa5 .nil .nil) .nil)
    (.node 0x80 .nil .nil)) (.node 0x5f (.node 0x78 (.node 0xae .nil .nil) .nil)
    (.node 0x91 .nil .nil)))) (.node 0xb (.node 0x27 (.node 0x50 (.node 0x67
    (.node 0x9d .nil .nil) .nil) (.node 0x7f (.node 0xb3 .nil .nil) .nil)) (.node 0x5d (.node 0x75
    (.node 0xac .nil .nil) .nil) (.node 0x8f .nil .nil))) (.node 0x42 (.node 0x56 (.node 0x71
    (.node 0xa9 .nil .nil) .nil) (.node 0x86 .nil .nil)) (.node 0x62 (.node 0x7a
    (.node 0xb1 .nil .nil) .nil) (.node 0x96 .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 3, 1] (.node [2, 3, 1]
    (.node [2, 2, 3, 2, 3, 3, 3, 3, 2, 3, 3, 2, 2, 3] (.node [3, 1] (.node [2, 2, 1]
    (.node [3, 1] .nil .nil) .nil) (.node [2, 1] (.node [0] .nil .nil) .nil))
    (.node [3, 2, 2, 2, 0] (.node [2, 1] (.node [0] .nil .nil) .nil) (.node [2, 1] .nil .nil)))
    (.node [2, 2, 2, 3, 2, 3, 2, 2, 2, 2, 2, 3, 2] (.node [2, 2, 1] (.node [3, 2, 3]
    (.node [2, 2, 2, 2] .nil .nil) .nil) (.node [2, 2, 2, 2, 3, 1] .nil .nil)) (.node [2, 3, 1]
    (.node [3, 3] (.node [2, 3, 1] .nil .nil) .nil) (.node [2, 3, 1, 2, 3] .nil .nil))))
    (.node [2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 2, 2, 2, 3]
    (.node [3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 2, 2, 3, 1] (.node [2, 3, 1]
    (.node [3, 2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 1] .nil .nil) .nil) (.node [3]
    (.node [2, 3] .nil .nil) .nil)) (.node [2, 1] (.node [2, 2, 1] (.node [4, 1] .nil .nil) .nil)
    (.node [2, 0] .nil .nil))) (.node [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] (.node [3, 1]
    (.node [2, 1] (.node [2, 0] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 2, 1] .nil .nil))
    (.node [2, 1] (.node [3, 2, 1] (.node [0] .nil .nil) .nil) (.node [2, 2, 2, 3, 1] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81fbc0ff38 (.node 0x6dff81ffc0ff7f (.node 0x6dff819ec0ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ff40ffff (.node 0x6dff81ffc0fffd .nil .nil) .nil) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff818ec0ffb8 (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0ffff .nil .nil)))
    (.node 0x6dff81bd40fff8 (.node 0x6dff81ffc0ff3d (.node 0x6dff81ff40ffff
    (.node 0x6dff818ec0ff3f .nil .nil) .nil) (.node 0x6dff81ffc0fffc .nil .nil))
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0x6dff81ff40ffff .nil .nil) .nil)
    (.node 0x6dff81fec0ffff .nil .nil)))) (.node 0x6dff818e40ffb9 (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffd .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ff40ffff .nil .nil) .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6dff81bfc0ffff (.node 0x6dff818ec0ffb9
    (.node 0x6dff81ffc0ffff (.node 0x6dff818ec0ffb9 .nil .nil) .nil)
    (.node 0x6dff81ffc0fffd .nil .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0ffbd .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b40 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 179) (movssXmmM32Effect (π.pc code 179) 8 0 (.rip (π.rel32 code 21))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 179) (ForAllInputs (DataLoadPre (π.pc code 179) (fun s => AddrMode.addr (.rip (π.rel32 code 21)) s ((π.pc code 179) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 179) 8 0 (.rip (π.rel32 code 21))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 180) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 180) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 180) (ForAllInputs (DataRetPre (π.pc code 180))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b39 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.fn "__math_oflowf", RegMap.args (entryMap (live 39)) 55⟩)

@[cfg_block] noncomputable def b38 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.fn "__math_uflowf", RegMap.args (entryMap (live 38)) 55⟩)

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 174) (movsdXmmM64Effect (π.pc code 174) 8 0 (.rip (π.rel32 code 18))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 174) (ForAllInputs (DataLoadPre (π.pc code 174) (fun s => AddrMode.addr (.rip (π.rel32 code 18)) s ((π.pc code 174) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 174) 8 0 (.rip (π.rel32 code 18))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 175) (comisdXmmXmmEffect (π.pc code 175) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 175) (comisdXmmXmmEffect (π.pc code 175) 4 0 1) (EffectPart.reads (.flag .CF) [.xmm 0, .xmm 1, .mxcsr] []) (.flag .CF)) #v[55, 24, 39]
    (.letOp (n := 59) (.exec (π.pc code 175) (FpMasked (fun s => s.RIP = (π.pc code 175))) (comisdXmmXmmEffect (π.pc code 175) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 24, 39]
    (.letOp (n := 60) (.pure (condOp 2)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 172) (comisdXmmM64Effect (π.pc code 172) 8 1 (.rip (π.rel32 code 17))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 172) (comisdXmmM64Effect (π.pc code 172) 8 1 (.rip (π.rel32 code 17))) (EffectPart.reads (.flag .CF) [.xmm 1, .mxcsr] []) (.flag .CF)) #v[24, 39]
    (.letOp (n := 57) (.out (π.pc code 172) (comisdXmmM64Effect (π.pc code 172) 8 1 (.rip (π.rel32 code 17))) (EffectPart.reads (.flag .ZF) [.xmm 1, .mxcsr] []) (.flag .ZF)) #v[24, 39]
    (.letOp (n := 58) (.exec (π.pc code 172) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 172) (fun s => AddrMode.addr (.rip (π.rel32 code 17)) s ((π.pc code 172) + BitVec.ofNat 64 8)) 8))) (comisdXmmM64Effect (π.pc code 172) 8 1 (.rip (π.rel32 code 17))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.letOp (n := 59) (.pure (condOp 7)) #v[56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b35 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.fn "__math_invalidf", RegMap.args (entryMap (live 35)) 55⟩)

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 169) (andEaxImm32Effect (π.pc code 169) 0x7fffffff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 169) (fun s => s.RIP = (π.pc code 169)) (andEaxImm32Effect (π.pc code 169) 0x7fffffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 165) (xorR32R32Effect (π.pc code 165) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 165) (fun s => s.RIP = (π.pc code 165)) (xorR32R32Effect (π.pc code 165) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 166) (testR32R32Effect (π.pc code 166) 2 1 2) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 2] []) (.flag .ZF)) #v[1, 2]
    (.letOp (n := 58) (.exec (π.pc code 166) (fun s => s.RIP = (π.pc code 166)) (testR32R32Effect (π.pc code 166) 2 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 59) (.out (π.pc code 167) (atFlags (condHolds 5) (setccR8Effect (π.pc code 167) 4 7)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 7))) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 167) (fun s => s.RIP = (π.pc code 167)) (atFlags (condHolds 5) (setccR8Effect (π.pc code 167) 4 7)) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[55, 57]
    (.letOp (n := 61) (.out (π.pc code 168) (shlR32Effect (π.pc code 168) 3 7 16) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 168) (fun s => s.RIP = (π.pc code 168)) (shlR32Effect (π.pc code 168) 3 7 16) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.terminate (.br ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 157) (movR32Imm32Effect (π.pc code 157) 5 1 0x96) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 157) (fun s => s.RIP = (π.pc code 157)) (movR32Imm32Effect (π.pc code 157) 5 1 0x96) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 158) (subR32R32Effect (π.pc code 158) 2 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 6] []) (.reg (.gpr 1))) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (subR32R32Effect (π.pc code 158) 2 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.out (π.pc code 159) (movR32Imm32Effect (π.pc code 159) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 159) (fun s => s.RIP = (π.pc code 159)) (movR32Imm32Effect (π.pc code 159) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 160) (shlR32ClEffect (π.pc code 160) 2 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 160) (fun s => s.RIP = (π.pc code 160)) (shlR32ClEffect (π.pc code 160) 2 6) (Reg.operands [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 161) (movR32R32Effect (π.pc code 161) 2 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 161) (fun s => s.RIP = (π.pc code 161)) (movR32R32Effect (π.pc code 161) 2 1 6) (Reg.operands [.gpr 6] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 162) (leaR32Effect (π.pc code 162) 3 6 (.base 6 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 162) (fun s => s.RIP = (π.pc code 162)) (leaR32Effect (π.pc code 162) 3 6 (.base 6 (.d8 0xff))) (Reg.operands [.gpr 6] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 163) (testR32R32Effect (π.pc code 163) 2 6 2) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 2] []) (.flag .ZF)) #v[65, 2]
    (.letOp (n := 68) (.exec (π.pc code 163) (fun s => s.RIP = (π.pc code 163)) (testR32R32Effect (π.pc code 163) 2 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[65, 2]
    (.letOp (n := 69) (.pure (condOp 5)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 35, RegMap.args [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 33, RegMap.args [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 65), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 155) (cmpR32Imm32Effect (π.pc code 155) 6 6 0x96) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 155) (cmpR32Imm32Effect (π.pc code 155) 6 6 0x96) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (cmpR32Imm32Effect (π.pc code 155) 6 6 0x96) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 34, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 32, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 150) (movR32R32Effect (π.pc code 150) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 150) (fun s => s.RIP = (π.pc code 150)) (movR32R32Effect (π.pc code 150) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 151) (shrR32Effect (π.pc code 151) 3 1 23) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 151) (fun s => s.RIP = (π.pc code 151)) (shrR32Effect (π.pc code 151) 3 1 23) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 152) (movzxR32R8Effect (π.pc code 152) 3 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 152) (fun s => s.RIP = (π.pc code 152)) (movzxR32R8Effect (π.pc code 152) 3 6 1) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 153) (cmpR8Imm8Effect (π.pc code 153) 3 1 0x7e) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[57]
    (.letOp (n := 62) (.out (π.pc code 153) (cmpR8Imm8Effect (π.pc code 153) 3 1 0x7e) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (cmpR8Imm8Effect (π.pc code 153) 3 1 0x7e) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 64) (.pure (condOp 6)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 35, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 31, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 145) (movssXmmM32Effect (π.pc code 145) 8 1 (.rip (π.rel32 code 15))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 145) (ForAllInputs (DataLoadPre (π.pc code 145) (fun s => AddrMode.addr (.rip (π.rel32 code 15)) s ((π.pc code 145) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 145) 8 1 (.rip (π.rel32 code 15))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 146) (divssXmmXmmEffect (π.pc code 146) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 146) (divssXmmXmmEffect (π.pc code 146) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 39]
    (.letOp (n := 59) (.exec (π.pc code 146) (FpMasked (fun s => s.RIP = (π.pc code 146))) (divssXmmXmmEffect (π.pc code 146) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 60) (.exec (π.pc code 147) (ForAllInputs (DataStorePre (π.pc code 147) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf4)) s ((π.pc code 147) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 147) 6 1 (.sib 4 none 0 (.d8 0xf4))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[58, 4]
    (.letOp (n := 61) (.out (π.pc code 148) (movssXmmM32Effect (π.pc code 148) 6 0 (.sib 4 none 0 (.d8 0xf4))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 148) (ForAllInputs (DataLoadPre (π.pc code 148) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf4)) s ((π.pc code 148) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 148) 6 0 (.sib 4 none 0 (.d8 0xf4))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 149) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 64) (.out (π.pc code 149) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 149) (ForAllInputs (DataRetPre (π.pc code 149))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 64), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 58), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66) (some ⟨63, by decide⟩)))))))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 143) (xorpsXmmM128Effect (π.pc code 143) 7 0 (.rip (π.rel32 code 14))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 143) (ForAllInputs (DataAlignedLoadPre (π.pc code 143) (fun s => AddrMode.addr (.rip (π.rel32 code 14)) s ((π.pc code 143) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 143) 7 0 (.rip (π.rel32 code 14))) (Reg.operands [.xmm 0] [])) #v[23]
    (.terminate (.br ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 141) (testR32R32Effect (π.pc code 141) 2 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[0, 2]
    (.letOp (n := 56) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (testR32R32Effect (π.pc code 141) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 134) (movR32Imm32Effect (π.pc code 134) 5 1 0x96) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (movR32Imm32Effect (π.pc code 134) 5 1 0x96) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 135) (subR32R32Effect (π.pc code 135) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (subR32R32Effect (π.pc code 135) 2 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 136) (movR32Imm32Effect (π.pc code 136) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (movR32Imm32Effect (π.pc code 136) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 137) (shlR32ClEffect (π.pc code 137) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (shlR32ClEffect (π.pc code 137) 2 0) (Reg.operands [.gpr 0, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 138) (leaR32Effect (π.pc code 138) 3 1 (.base 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (leaR32Effect (π.pc code 138) 3 1 (.base 0 (.d8 0xff))) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 139) (testR32R32Effect (π.pc code 139) 2 1 2) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 2] []) (.flag .ZF)) #v[63, 2]
    (.letOp (n := 66) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (testR32R32Effect (π.pc code 139) 2 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[63, 2]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 23, RegMap.args [(0, 61), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 27, RegMap.args [(0, 61), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 128) (movR32R32Effect (π.pc code 128) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (movR32R32Effect (π.pc code 128) 2 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 129) (shrR32Effect (π.pc code 129) 3 0 23) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (shrR32Effect (π.pc code 129) 3 0 23) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 130) (movzxR32R8Effect (π.pc code 130) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (movzxR32R8Effect (π.pc code 130) 3 0 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 131) (leaR32Effect (π.pc code 131) 3 1 (.base 0 (.d8 0x81))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (leaR32Effect (π.pc code 131) 3 1 (.base 0 (.d8 0x81))) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 132) (cmpR32Imm8Effect (π.pc code 132) 3 1 0x17) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 132) (cmpR32Imm8Effect (π.pc code 132) 3 1 0x17) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (cmpR32Imm8Effect (π.pc code 132) 3 1 0x17) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 66) (.pure (condOp 7)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 23, RegMap.args [(0, 59), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 26, RegMap.args [(0, 59), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 127) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 127) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 127) (ForAllInputs (DataRetPre (π.pc code 127))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 125) (testR32R32Effect (π.pc code 125) 2 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (testR32R32Effect (π.pc code 125) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 122) (mulssXmmXmmEffect (π.pc code 122) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 122) (mulssXmmXmmEffect (π.pc code 122) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 122) (FpMasked (fun s => s.RIP = (π.pc code 122))) (mulssXmmXmmEffect (π.pc code 122) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 123) (testR32R32Effect (π.pc code 123) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 59) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (testR32R32Effect (π.pc code 123) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 60) (.pure (condOp 8)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 58), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 58), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 120) (addssXmmXmmEffect (π.pc code 120) 4 0 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[23, 26, 39]
    (.letOp (n := 56) (.out (π.pc code 120) (addssXmmXmmEffect (π.pc code 120) 4 0 3) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 3, .mxcsr] []) (.reg (.xmm 0))) #v[23, 26, 39]
    (.letOp (n := 57) (.exec (π.pc code 120) (FpMasked (fun s => s.RIP = (π.pc code 120))) (addssXmmXmmEffect (π.pc code 120) 4 0 3) (Reg.operands [.xmm 0, .xmm 3, .mxcsr] [])) #v[23, 26, 39]
    (.letOp (n := 58) (.out (π.pc code 121) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 121) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 121) (ForAllInputs (DataRetPre (π.pc code 121))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 117) (addR32R32Effect (π.pc code 117) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (addR32R32Effect (π.pc code 117) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 118) (cmpR32Imm32Effect (π.pc code 118) 6 1 0xff000000) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (cmpR32Imm32Effect (π.pc code 118) 6 1 0xff000000) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 16, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 21, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 115) (testR32R32Effect (π.pc code 115) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (testR32R32Effect (π.pc code 115) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 113) (cmpEaxImm32Effect (π.pc code 113) 0x3f800000) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (cmpEaxImm32Effect (π.pc code 113) 0x3f800000) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 110) (mulssXmmXmmEffect (π.pc code 110) 4 3 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[26, 26, 39]
    (.letOp (n := 56) (.out (π.pc code 110) (mulssXmmXmmEffect (π.pc code 110) 4 3 3) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 3, .mxcsr] []) (.reg (.xmm 3))) #v[26, 26, 39]
    (.letOp (n := 57) (.exec (π.pc code 110) (FpMasked (fun s => s.RIP = (π.pc code 110))) (mulssXmmXmmEffect (π.pc code 110) 4 3 3) (Reg.operands [.xmm 3, .xmm 3, .mxcsr] [])) #v[26, 26, 39]
    (.letOp (n := 58) (.out (π.pc code 111) (movapsXmmXmmEffect (π.pc code 111) 3 0 3) (EffectPart.reads (.reg (.xmm 0)) [.xmm 3] []) (.reg (.xmm 0))) #v[56]
    (.letOp (n := 59) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (movapsXmmXmmEffect (π.pc code 111) 3 0 3) (Reg.operands [.xmm 3] [])) #v[56]
    (.letOp (n := 60) (.out (π.pc code 112) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 61) (.out (π.pc code 112) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 112) (ForAllInputs (DataRetPre (π.pc code 112))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 103) (cmpEaxImm32Effect (π.pc code 103) 0x7effffff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 103) (cmpEaxImm32Effect (π.pc code 103) 0x7effffff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (cmpEaxImm32Effect (π.pc code 103) 0x7effffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 104) (notR32Effect (π.pc code 104) 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (notR32Effect (π.pc code 104) 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.out (π.pc code 105) (pxorXmmXmmEffect (π.pc code 105) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 61) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (pxorXmmXmmEffect (π.pc code 105) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 62) (.out (π.pc code 106) (atFlags (condHolds 7) (setccR8Effect (π.pc code 106) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 0))) #v[0, 55, 56]
    (.letOp (n := 63) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (atFlags (condHolds 7) (setccR8Effect (π.pc code 106) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[0, 55, 56]
    (.letOp (n := 64) (.out (π.pc code 107) (shrR32Effect (π.pc code 107) 3 2 31) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[58]
    (.letOp (n := 65) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (shrR32Effect (π.pc code 107) 3 2 31) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[58]
    (.letOp (n := 66) (.out (π.pc code 108) (cmpR8R8Effect (π.pc code 108) 2 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[62, 64]
    (.letOp (n := 67) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (cmpR8R8Effect (π.pc code 108) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[62, 64]
    (.letOp (n := 68) (.pure (condOp 5)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 24, RegMap.args [(0, 62), (1, 1), (2, 64), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 17, RegMap.args [(0, 62), (1, 1), (2, 64), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (22, 22), (23, 60), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (movssXmmM32Effect (π.pc code 100) 8 0 (.rip (π.rel32 code 13))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 100) (ForAllInputs (DataLoadPre (π.pc code 100) (fun s => AddrMode.addr (.rip (π.rel32 code 13)) s ((π.pc code 100) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 100) 8 0 (.rip (π.rel32 code 13))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 101) (cmpEaxImm32Effect (π.pc code 101) 0x7f000000) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (cmpEaxImm32Effect (π.pc code 101) 0x7f000000) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 98) (cmpR32Imm32Effect (π.pc code 98) 6 1 0xff000000) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (cmpR32Imm32Effect (π.pc code 98) 6 1 0xff000000) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (addR32R32Effect (π.pc code 95) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 0] []) (.reg (.gpr 0))) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (addR32R32Effect (π.pc code 95) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 96) (cmpEaxImm32Effect (π.pc code 96) 0xff000000) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 96) (cmpEaxImm32Effect (π.pc code 96) 0xff000000) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (cmpEaxImm32Effect (π.pc code 96) 0xff000000) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 21, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 14, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (testR32R32Effect (π.pc code 93) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[1, 1]
    (.letOp (n := 56) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (testR32R32Effect (π.pc code 93) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (mulssXmmM32Effect (π.pc code 88) 8 0 (.rip (π.rel32 code 12))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 88) (mulssXmmM32Effect (π.pc code 88) 8 0 (.rip (π.rel32 code 12))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 39]
    (.letOp (n := 57) (.exec (π.pc code 88) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 88) (fun s => AddrMode.addr (.rip (π.rel32 code 12)) s ((π.pc code 88) + BitVec.ofNat 64 8)) 4))) (mulssXmmM32Effect (π.pc code 88) 8 0 (.rip (π.rel32 code 12))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.letOp (n := 58) (.out (π.pc code 89) (movdR32XmmEffect (π.pc code 89) 4 0 0) (EffectPart.reads (.reg (.gpr 0)) [.xmm 0] []) (.reg (.gpr 0))) #v[56]
    (.letOp (n := 59) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (movdR32XmmEffect (π.pc code 89) 4 0 0) (Reg.operands [.xmm 0] [])) #v[56]
    (.letOp (n := 60) (.out (π.pc code 90) (andEaxImm32Effect (π.pc code 90) 0x7fffffff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[58]
    (.letOp (n := 61) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (andEaxImm32Effect (π.pc code 90) 0x7fffffff) (Reg.operands [.gpr 0] [])) #v[58]
    (.letOp (n := 62) (.out (π.pc code 91) (subEaxImm32Effect (π.pc code 91) 0xb800000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[60]
    (.letOp (n := 63) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (subEaxImm32Effect (π.pc code 91) 0xb800000) (Reg.operands [.gpr 0] [])) #v[60]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 62), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (25, 25), (26, 26), (27, 27), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 86) (cmpEaxImm32Effect (π.pc code 86) 0x7fffff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 86) (cmpEaxImm32Effect (π.pc code 86) 0x7fffff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (cmpEaxImm32Effect (π.pc code 86) 0x7fffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 2, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 11, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (25, 25), (26, 26), (27, 27), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (xorR32R32Effect (π.pc code 83) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (xorR32R32Effect (π.pc code 83) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 84) (testR32R32Effect (π.pc code 84) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (testR32R32Effect (π.pc code 84) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 8)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 30, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 10, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 80) (leaR32Effect (π.pc code 80) 4 1 (.sib 0 (some 0) 0 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 0] []) (.reg (.gpr 1))) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (leaR32Effect (π.pc code 80) 4 1 (.sib 0 (some 0) 0 (.d8 0xff))) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.out (π.pc code 81) (cmpR32Imm32Effect (π.pc code 81) 6 1 0xfefffffe) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 81) (cmpR32Imm32Effect (π.pc code 81) 6 1 0xfefffffe) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (cmpR32Imm32Effect (π.pc code 81) 6 1 0xfefffffe) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 22, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 78) (cmpR32Imm32Effect (π.pc code 78) 6 6 0xfefffffe) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 56) (.out (π.pc code 78) (cmpR32Imm32Effect (π.pc code 78) 6 6 0xfefffffe) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (cmpR32Imm32Effect (π.pc code 78) 6 6 0xfefffffe) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (addR64M64Effect (π.pc code 66) 0 (.sib 2 (some 1) 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2, .gpr 1] []) (.reg (.gpr 0))) #v[0, 2, 1]
    (.letOp (n := 56) (.exec (π.pc code 66) (ForAllInputs (DataLoadPre (π.pc code 66) (fun s => AddrMode.addr (.sib 2 (some 1) 3 .none) s ((π.pc code 66) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 66) 0 (.sib 2 (some 1) 3 .none)) (Reg.operands [.gpr 0, .gpr 2, .gpr 1] [])) #v[0, 2, 1]
    (.letOp (n := 57) (.out (π.pc code 67) (movqXmmR64Effect (π.pc code 67) 5 7 0) (EffectPart.reads (.reg (.xmm 7)) [.gpr 0] []) (.reg (.xmm 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (movqXmmR64Effect (π.pc code 67) 5 7 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 68) (mulsdXmmXmmEffect (π.pc code 68) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[25, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 68) (mulsdXmmXmmEffect (π.pc code 68) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[25, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 68) (FpMasked (fun s => s.RIP = (π.pc code 68))) (mulsdXmmXmmEffect (π.pc code 68) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[25, 24, 39]
    (.letOp (n := 62) (.out (π.pc code 69) (mulsdXmmXmmEffect (π.pc code 69) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 24, 59]
    (.letOp (n := 63) (.out (π.pc code 69) (mulsdXmmXmmEffect (π.pc code 69) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 24, 59]
    (.letOp (n := 64) (.exec (π.pc code 69) (FpMasked (fun s => s.RIP = (π.pc code 69))) (mulsdXmmXmmEffect (π.pc code 69) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 24, 59]
    (.letOp (n := 65) (.out (π.pc code 70) (mulsdXmmXmmEffect (π.pc code 70) 4 1 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 24, 62]
    (.letOp (n := 66) (.out (π.pc code 70) (mulsdXmmXmmEffect (π.pc code 70) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 24, 62]
    (.letOp (n := 67) (.exec (π.pc code 70) (FpMasked (fun s => s.RIP = (π.pc code 70))) (mulsdXmmXmmEffect (π.pc code 70) 4 1 1) (Reg.operands [.xmm 1, .xmm 1, .mxcsr] [])) #v[24, 24, 62]
    (.letOp (n := 68) (.out (π.pc code 71) (addsdXmmM64Effect (π.pc code 71) 8 0 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[63, 65]
    (.letOp (n := 69) (.out (π.pc code 71) (addsdXmmM64Effect (π.pc code 71) 8 0 (.rip (π.rel32 code 11))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[63, 65]
    (.letOp (n := 70) (.exec (π.pc code 71) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 71) (fun s => AddrMode.addr (.rip (π.rel32 code 11)) s ((π.pc code 71) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 71) 8 0 (.rip (π.rel32 code 11))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[63, 65]
    (.letOp (n := 71) (.out (π.pc code 72) (addsdXmmXmmEffect (π.pc code 72) 4 2 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[60, 28, 68]
    (.letOp (n := 72) (.out (π.pc code 72) (addsdXmmXmmEffect (π.pc code 72) 4 2 5) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 5, .mxcsr] []) (.reg (.xmm 2))) #v[60, 28, 68]
    (.letOp (n := 73) (.exec (π.pc code 72) (FpMasked (fun s => s.RIP = (π.pc code 72))) (addsdXmmXmmEffect (π.pc code 72) 4 2 5) (Reg.operands [.xmm 2, .xmm 5, .mxcsr] [])) #v[60, 28, 68]
    (.letOp (n := 74) (.out (π.pc code 73) (mulsdXmmXmmEffect (π.pc code 73) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[69, 66, 71]
    (.letOp (n := 75) (.out (π.pc code 73) (mulsdXmmXmmEffect (π.pc code 73) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[69, 66, 71]
    (.letOp (n := 76) (.exec (π.pc code 73) (FpMasked (fun s => s.RIP = (π.pc code 73))) (mulsdXmmXmmEffect (π.pc code 73) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[69, 66, 71]
    (.letOp (n := 77) (.out (π.pc code 74) (addsdXmmXmmEffect (π.pc code 74) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[75, 72, 74]
    (.letOp (n := 78) (.out (π.pc code 74) (addsdXmmXmmEffect (π.pc code 74) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[75, 72, 74]
    (.letOp (n := 79) (.exec (π.pc code 74) (FpMasked (fun s => s.RIP = (π.pc code 74))) (addsdXmmXmmEffect (π.pc code 74) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[75, 72, 74]
    (.letOp (n := 80) (.out (π.pc code 75) (mulsdXmmXmmEffect (π.pc code 75) 4 0 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[78, 57, 77]
    (.letOp (n := 81) (.out (π.pc code 75) (mulsdXmmXmmEffect (π.pc code 75) 4 0 7) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 7, .mxcsr] []) (.reg (.xmm 0))) #v[78, 57, 77]
    (.letOp (n := 82) (.exec (π.pc code 75) (FpMasked (fun s => s.RIP = (π.pc code 75))) (mulsdXmmXmmEffect (π.pc code 75) 4 0 7) (Reg.operands [.xmm 0, .xmm 7, .mxcsr] [])) #v[78, 57, 77]
    (.letOp (n := 83) (.out (π.pc code 76) (cvtsd2ssXmmXmmEffect (π.pc code 76) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[81, 81, 80]
    (.letOp (n := 84) (.out (π.pc code 76) (cvtsd2ssXmmXmmEffect (π.pc code 76) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[81, 81, 80]
    (.letOp (n := 85) (.exec (π.pc code 76) (FpMasked (fun s => s.RIP = (π.pc code 76))) (cvtsd2ssXmmXmmEffect (π.pc code 76) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[81, 81, 80]
    (.letOp (n := 86) (.out (π.pc code 77) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 87) (.out (π.pc code 77) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 88) (.exec (π.pc code 77) (ForAllInputs (DataRetPre (π.pc code 77))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 87), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 66), (25, 72), (26, 26), (27, 27), (28, 28), (29, 29), (30, 57), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 89) (some ⟨86, by decide⟩))))))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movsdXmmM64Effect (π.pc code 53) 8 2 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 53) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 53) 8 2 (.rip (π.rel32 code 7))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 54) (movapdXmmXmmEffect (π.pc code 54) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movapdXmmXmmEffect (π.pc code 54) 4 0 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 59) (.out (π.pc code 55) (leaR64Effect (π.pc code 55) 2 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (leaR64Effect (π.pc code 55) 2 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 56) (addsdXmmXmmEffect (π.pc code 56) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[57, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 56) (addsdXmmXmmEffect (π.pc code 56) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[57, 55, 39]
    (.letOp (n := 63) (.exec (π.pc code 56) (FpMasked (fun s => s.RIP = (π.pc code 56))) (addsdXmmXmmEffect (π.pc code 56) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[57, 55, 39]
    (.letOp (n := 64) (.out (π.pc code 57) (movqR64XmmEffect (π.pc code 57) 5 0 0) (EffectPart.reads (.reg (.gpr 0)) [.xmm 0] []) (.reg (.gpr 0))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movqR64XmmEffect (π.pc code 57) 5 0 0) (Reg.operands [.xmm 0] [])) #v[62]
    (.letOp (n := 66) (.out (π.pc code 58) (subsdXmmXmmEffect (π.pc code 58) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[62, 55, 61]
    (.letOp (n := 67) (.out (π.pc code 58) (subsdXmmXmmEffect (π.pc code 58) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[62, 55, 61]
    (.letOp (n := 68) (.exec (π.pc code 58) (FpMasked (fun s => s.RIP = (π.pc code 58))) (subsdXmmXmmEffect (π.pc code 58) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[62, 55, 61]
    (.letOp (n := 69) (.out (π.pc code 59) (movsdXmmM64Effect (π.pc code 59) 8 2 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.rip (π.rel32 code 9)) s ((π.pc code 59) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 59) 8 2 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 60) (movR64R64Effect (π.pc code 60) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[64]
    (.letOp (n := 72) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (movR64R64Effect (π.pc code 60) 1 0) (Reg.operands [.gpr 0] [])) #v[64]
    (.letOp (n := 73) (.out (π.pc code 61) (addR64R64Effect (π.pc code 61) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[64, 7]
    (.letOp (n := 74) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (addR64R64Effect (π.pc code 61) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[64, 7]
    (.letOp (n := 75) (.out (π.pc code 62) (andR32Imm8Effect (π.pc code 62) 3 1 0x1f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[71]
    (.letOp (n := 76) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (andR32Imm8Effect (π.pc code 62) 3 1 0x1f) (Reg.operands [.gpr 1] [])) #v[71]
    (.letOp (n := 77) (.out (π.pc code 63) (shlR64Effect (π.pc code 63) 4 0 47) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[73]
    (.letOp (n := 78) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (shlR64Effect (π.pc code 63) 4 0 47) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[73]
    (.letOp (n := 79) (.out (π.pc code 64) (subsdXmmXmmEffect (π.pc code 64) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 67, 66]
    (.letOp (n := 80) (.out (π.pc code 64) (subsdXmmXmmEffect (π.pc code 64) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[24, 67, 66]
    (.letOp (n := 81) (.exec (π.pc code 64) (FpMasked (fun s => s.RIP = (π.pc code 64))) (subsdXmmXmmEffect (π.pc code 64) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 67, 66]
    (.letOp (n := 82) (.out (π.pc code 65) (movsdXmmM64Effect (π.pc code 65) 8 0 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 83) (.exec (π.pc code 65) (ForAllInputs (DataLoadPre (π.pc code 65) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 65) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 65) 8 0 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 77), (1, 75), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 82), (24, 80), (25, 69), (26, 26), (27, 27), (28, 28), (29, 29), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 84⟩))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (mulsdXmmXmmEffect (π.pc code 39) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[23, 25, 39]
    (.letOp (n := 56) (.out (π.pc code 39) (mulsdXmmXmmEffect (π.pc code 39) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[23, 25, 39]
    (.letOp (n := 57) (.exec (π.pc code 39) (FpMasked (fun s => s.RIP = (π.pc code 39))) (mulsdXmmXmmEffect (π.pc code 39) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[23, 25, 39]
    (.letOp (n := 58) (.out (π.pc code 40) (addsdXmmM64Effect (π.pc code 40) 8 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[56, 55]
    (.letOp (n := 59) (.out (π.pc code 40) (addsdXmmM64Effect (π.pc code 40) 8 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[56, 55]
    (.letOp (n := 60) (.exec (π.pc code 40) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 40) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 40) 8 0 (.rip (π.rel32 code 4))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[56, 55]
    (.letOp (n := 61) (.out (π.pc code 41) (mulsdXmmM64Effect (π.pc code 41) 8 2 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[25, 58]
    (.letOp (n := 62) (.out (π.pc code 41) (mulsdXmmM64Effect (π.pc code 41) 8 2 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr] []) (.reg (.xmm 2))) #v[25, 58]
    (.letOp (n := 63) (.exec (π.pc code 41) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 41) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 41) 8 2 (.rip (π.rel32 code 5))) (Reg.operands [.xmm 2, .mxcsr] [])) #v[25, 58]
    (.letOp (n := 64) (.out (π.pc code 42) (mulsdXmmXmmEffect (π.pc code 42) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[59, 24, 61]
    (.letOp (n := 65) (.out (π.pc code 42) (mulsdXmmXmmEffect (π.pc code 42) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[59, 24, 61]
    (.letOp (n := 66) (.exec (π.pc code 42) (FpMasked (fun s => s.RIP = (π.pc code 42))) (mulsdXmmXmmEffect (π.pc code 42) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[59, 24, 61]
    (.letOp (n := 67) (.out (π.pc code 43) (movsdXmmM64Effect (π.pc code 43) 8 1 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 43) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 43) 8 1 (.rip (π.rel32 code 6))) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 44) (addsdXmmXmmEffect (π.pc code 44) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[67, 62, 64]
    (.letOp (n := 70) (.out (π.pc code 44) (addsdXmmXmmEffect (π.pc code 44) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[67, 62, 64]
    (.letOp (n := 71) (.exec (π.pc code 44) (FpMasked (fun s => s.RIP = (π.pc code 44))) (addsdXmmXmmEffect (π.pc code 44) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[67, 62, 64]
    (.letOp (n := 72) (.out (π.pc code 45) (mulsdXmmXmmEffect (π.pc code 45) 4 1 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[70, 29, 69]
    (.letOp (n := 73) (.out (π.pc code 45) (mulsdXmmXmmEffect (π.pc code 45) 4 1 6) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 6, .mxcsr] []) (.reg (.xmm 1))) #v[70, 29, 69]
    (.letOp (n := 74) (.exec (π.pc code 45) (FpMasked (fun s => s.RIP = (π.pc code 45))) (mulsdXmmXmmEffect (π.pc code 45) 4 1 6) (Reg.operands [.xmm 1, .xmm 6, .mxcsr] [])) #v[70, 29, 69]
    (.letOp (n := 75) (.out (π.pc code 46) (addsdXmmXmmEffect (π.pc code 46) 4 1 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[73, 27, 72]
    (.letOp (n := 76) (.out (π.pc code 46) (addsdXmmXmmEffect (π.pc code 46) 4 1 4) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.xmm 1))) #v[73, 27, 72]
    (.letOp (n := 77) (.exec (π.pc code 46) (FpMasked (fun s => s.RIP = (π.pc code 46))) (addsdXmmXmmEffect (π.pc code 46) 4 1 4) (Reg.operands [.xmm 1, .xmm 4, .mxcsr] [])) #v[73, 27, 72]
    (.letOp (n := 78) (.out (π.pc code 47) (addsdXmmXmmEffect (π.pc code 47) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[76, 65, 75]
    (.letOp (n := 79) (.out (π.pc code 47) (addsdXmmXmmEffect (π.pc code 47) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[76, 65, 75]
    (.letOp (n := 80) (.exec (π.pc code 47) (FpMasked (fun s => s.RIP = (π.pc code 47))) (addsdXmmXmmEffect (π.pc code 47) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[76, 65, 75]
    (.letOp (n := 81) (.out (π.pc code 48) (mulsdXmmXmmEffect (π.pc code 48) 4 1 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[79, 26, 78]
    (.letOp (n := 82) (.out (π.pc code 48) (mulsdXmmXmmEffect (π.pc code 48) 4 1 3) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 3, .mxcsr] []) (.reg (.xmm 1))) #v[79, 26, 78]
    (.letOp (n := 83) (.exec (π.pc code 48) (FpMasked (fun s => s.RIP = (π.pc code 48))) (mulsdXmmXmmEffect (π.pc code 48) 4 1 3) (Reg.operands [.xmm 1, .xmm 3, .mxcsr] [])) #v[79, 26, 78]
    (.letOp (n := 84) (.out (π.pc code 49) (movqR64XmmEffect (π.pc code 49) 5 0 1) (EffectPart.reads (.reg (.gpr 0)) [.xmm 1] []) (.reg (.gpr 0))) #v[82]
    (.letOp (n := 85) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movqR64XmmEffect (π.pc code 49) 5 0 1) (Reg.operands [.xmm 1] [])) #v[82]
    (.letOp (n := 86) (.out (π.pc code 50) (shrR64Effect (π.pc code 50) 4 0 47) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[84]
    (.letOp (n := 87) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (shrR64Effect (π.pc code 50) 4 0 47) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[84]
    (.letOp (n := 88) (.out (π.pc code 51) (cmpAxImm16Effect (π.pc code 51) 0x80be) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[86]
    (.letOp (n := 89) (.out (π.pc code 51) (cmpAxImm16Effect (π.pc code 51) 0x80be) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[86]
    (.letOp (n := 90) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (cmpAxImm16Effect (π.pc code 51) 0x80be) (Reg.operands [.gpr 0] [])) #v[86]
    (.letOp (n := 91) (.pure (condOp 7)) #v[88, 89]
    (.terminate (.condBr (Fin.last 91) ⟨.local 36, RegMap.args [(0, 86), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (19, 89), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 92⟩ ⟨.local 5, RegMap.args [(0, 86), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 88), (19, 89), (22, 22), (23, 65), (24, 82), (25, 62), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 81), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 92⟩))))))))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movdXmmR32Effect (π.pc code 25) 4 7 0) (EffectPart.reads (.reg (.xmm 7)) [.gpr 0] []) (.reg (.xmm 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movdXmmR32Effect (π.pc code 25) 4 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 26) (shlR64Effect (π.pc code 26) 4 1 4) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (shlR64Effect (π.pc code 26) 4 1 4) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 27) (cvtss2sdXmmXmmEffect (π.pc code 27) 4 2 7) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 7, .mxcsr] []) (.reg (.mxcsr))) #v[25, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 27) (cvtss2sdXmmXmmEffect (π.pc code 27) 4 2 7) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 7, .mxcsr] []) (.reg (.xmm 2))) #v[25, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 27) (FpMasked (fun s => s.RIP = (π.pc code 27))) (cvtss2sdXmmXmmEffect (π.pc code 27) 4 2 7) (Reg.operands [.xmm 2, .xmm 7, .mxcsr] [])) #v[25, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 28) (addR64R64Effect (π.pc code 28) 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 6] []) (.reg (.gpr 1))) #v[57, 6]
    (.letOp (n := 63) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (addR64R64Effect (π.pc code 28) 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[57, 6]
    (.letOp (n := 64) (.out (π.pc code 29) (mulsdXmmM64Effect (π.pc code 29) 4 2 (.base 1 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 1] []) (.reg (.mxcsr))) #v[60, 59, 62]
    (.letOp (n := 65) (.out (π.pc code 29) (mulsdXmmM64Effect (π.pc code 29) 4 2 (.base 1 .none)) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr, .gpr 1] []) (.reg (.xmm 2))) #v[60, 59, 62]
    (.letOp (n := 66) (.exec (π.pc code 29) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 29) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 29) + BitVec.ofNat 64 4)) 8))) (mulsdXmmM64Effect (π.pc code 29) 4 2 (.base 1 .none)) (Reg.operands [.xmm 2, .mxcsr, .gpr 1] [])) #v[60, 59, 62]
    (.letOp (n := 67) (.out (π.pc code 30) (addsdXmmM64Effect (π.pc code 30) 5 4 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .mxcsr, .gpr 1] []) (.reg (.mxcsr))) #v[27, 64, 62]
    (.letOp (n := 68) (.out (π.pc code 30) (addsdXmmM64Effect (π.pc code 30) 5 4 (.base 1 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .mxcsr, .gpr 1] []) (.reg (.xmm 4))) #v[27, 64, 62]
    (.letOp (n := 69) (.exec (π.pc code 30) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.base 1 (.d8 0x8)) s ((π.pc code 30) + BitVec.ofNat 64 5)) 8))) (addsdXmmM64Effect (π.pc code 30) 5 4 (.base 1 (.d8 0x8))) (Reg.operands [.xmm 4, .mxcsr, .gpr 1] [])) #v[27, 64, 62]
    (.letOp (n := 70) (.out (π.pc code 31) (subsdXmmXmmEffect (π.pc code 31) 4 2 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[65, 28, 67]
    (.letOp (n := 71) (.out (π.pc code 31) (subsdXmmXmmEffect (π.pc code 31) 4 2 5) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 5, .mxcsr] []) (.reg (.xmm 2))) #v[65, 28, 67]
    (.letOp (n := 72) (.exec (π.pc code 31) (FpMasked (fun s => s.RIP = (π.pc code 31))) (subsdXmmXmmEffect (π.pc code 31) 4 2 5) (Reg.operands [.xmm 2, .xmm 5, .mxcsr] [])) #v[65, 28, 67]
    (.letOp (n := 73) (.out (π.pc code 32) (mulsdXmmXmmEffect (π.pc code 32) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[23, 71, 70]
    (.letOp (n := 74) (.out (π.pc code 32) (mulsdXmmXmmEffect (π.pc code 32) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[23, 71, 70]
    (.letOp (n := 75) (.exec (π.pc code 32) (FpMasked (fun s => s.RIP = (π.pc code 32))) (mulsdXmmXmmEffect (π.pc code 32) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[23, 71, 70]
    (.letOp (n := 76) (.out (π.pc code 33) (movapdXmmXmmEffect (π.pc code 33) 4 6 2) (EffectPart.reads (.reg (.xmm 6)) [.xmm 2] []) (.reg (.xmm 6))) #v[71]
    (.letOp (n := 77) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movapdXmmXmmEffect (π.pc code 33) 4 6 2) (Reg.operands [.xmm 2] [])) #v[71]
    (.letOp (n := 78) (.out (π.pc code 34) (mulsdXmmXmmEffect (π.pc code 34) 4 6 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 6, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[76, 71, 73]
    (.letOp (n := 79) (.out (π.pc code 34) (mulsdXmmXmmEffect (π.pc code 34) 4 6 2) (EffectPart.reads (.reg (.xmm 6)) [.xmm 6, .xmm 2, .mxcsr] []) (.reg (.xmm 6))) #v[76, 71, 73]
    (.letOp (n := 80) (.exec (π.pc code 34) (FpMasked (fun s => s.RIP = (π.pc code 34))) (mulsdXmmXmmEffect (π.pc code 34) 4 6 2) (Reg.operands [.xmm 6, .xmm 2, .mxcsr] [])) #v[76, 71, 73]
    (.letOp (n := 81) (.out (π.pc code 35) (addsdXmmXmmEffect (π.pc code 35) 4 4 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[68, 74, 78]
    (.letOp (n := 82) (.out (π.pc code 35) (addsdXmmXmmEffect (π.pc code 35) 4 4 0) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 0, .mxcsr] []) (.reg (.xmm 4))) #v[68, 74, 78]
    (.letOp (n := 83) (.exec (π.pc code 35) (FpMasked (fun s => s.RIP = (π.pc code 35))) (addsdXmmXmmEffect (π.pc code 35) 4 4 0) (Reg.operands [.xmm 4, .xmm 0, .mxcsr] [])) #v[68, 74, 78]
    (.letOp (n := 84) (.out (π.pc code 36) (movsdXmmM64Effect (π.pc code 36) 8 0 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 85) (.exec (π.pc code 36) (ForAllInputs (DataLoadPre (π.pc code 36) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 36) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 36) 8 0 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 86) (.out (π.pc code 37) (movapdXmmXmmEffect (π.pc code 37) 4 1 6) (EffectPart.reads (.reg (.xmm 1)) [.xmm 6] []) (.reg (.xmm 1))) #v[79]
    (.letOp (n := 87) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movapdXmmXmmEffect (π.pc code 37) 4 1 6) (Reg.operands [.xmm 6] [])) #v[79]
    (.letOp (n := 88) (.out (π.pc code 38) (mulsdXmmXmmEffect (π.pc code 38) 4 1 6) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 6, .mxcsr] []) (.reg (.mxcsr))) #v[86, 79, 81]
    (.letOp (n := 89) (.out (π.pc code 38) (mulsdXmmXmmEffect (π.pc code 38) 4 1 6) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 6, .mxcsr] []) (.reg (.xmm 1))) #v[86, 79, 81]
    (.letOp (n := 90) (.exec (π.pc code 38) (FpMasked (fun s => s.RIP = (π.pc code 38))) (mulsdXmmXmmEffect (π.pc code 38) 4 1 6) (Reg.operands [.xmm 1, .xmm 6, .mxcsr] [])) #v[86, 79, 81]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 62), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 89), (25, 71), (26, 26), (27, 82), (28, 28), (29, 79), (30, 55), (31, 31), (32, 32), (39, 88), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 91⟩)))))))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (leaR32Effect (π.pc code 11) 6 2 (.base 0 (.d32 0xc0cd0000))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (leaR32Effect (π.pc code 11) 6 2 (.base 0 (.d32 0xc0cd0000))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 12) (pxorXmmXmmEffect (π.pc code 12) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (pxorXmmXmmEffect (π.pc code 12) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 59) (.out (π.pc code 13) (leaR64Effect (π.pc code 13) 6 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (leaR64Effect (π.pc code 13) 6 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 14) (movsdXmmM64Effect (π.pc code 14) 8 5 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 5)) [] []) (.reg (.xmm 5))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 14) (ForAllInputs (DataLoadPre (π.pc code 14) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 14) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 14) 8 5 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 15) (movR32R32Effect (π.pc code 15) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR32R32Effect (π.pc code 15) 2 1 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 16) (andR32Imm32Effect (π.pc code 16) 6 2 0xff800000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (andR32Imm32Effect (π.pc code 16) 6 2 0xff800000) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 67) (.out (π.pc code 17) (pxorXmmXmmEffect (π.pc code 17) 4 4 4) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 4] []) (.reg (.xmm 4))) #v[27, 27]
    (.letOp (n := 68) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (pxorXmmXmmEffect (π.pc code 17) 4 4 4) (Reg.operands [.xmm 4, .xmm 4] [])) #v[27, 27]
    (.letOp (n := 69) (.out (π.pc code 18) (cvtss2sdXmmXmmEffect (π.pc code 18) 4 3 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[26, 26, 39]
    (.letOp (n := 70) (.out (π.pc code 18) (cvtss2sdXmmXmmEffect (π.pc code 18) 4 3 3) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 3, .mxcsr] []) (.reg (.xmm 3))) #v[26, 26, 39]
    (.letOp (n := 71) (.exec (π.pc code 18) (FpMasked (fun s => s.RIP = (π.pc code 18))) (cvtss2sdXmmXmmEffect (π.pc code 18) 4 3 3) (Reg.operands [.xmm 3, .xmm 3, .mxcsr] [])) #v[26, 26, 39]
    (.letOp (n := 72) (.out (π.pc code 19) (shrR32Effect (π.pc code 19) 3 1 19) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 73) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (shrR32Effect (π.pc code 19) 3 1 19) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.letOp (n := 74) (.out (π.pc code 20) (subR32R32Effect (π.pc code 20) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 65]
    (.letOp (n := 75) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (subR32R32Effect (π.pc code 20) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 65]
    (.letOp (n := 76) (.out (π.pc code 21) (movsdXmmM64Effect (π.pc code 21) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 77) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 21) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 21) 8 0 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 78) (.out (π.pc code 22) (sarR32Effect (π.pc code 22) 3 2 23) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[65]
    (.letOp (n := 79) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (sarR32Effect (π.pc code 22) 3 2 23) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[65]
    (.letOp (n := 80) (.out (π.pc code 23) (andR32Imm8Effect (π.pc code 23) 3 1 0xf) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[72]
    (.letOp (n := 81) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (andR32Imm8Effect (π.pc code 23) 3 1 0xf) (Reg.operands [.gpr 1] [])) #v[72]
    (.letOp (n := 82) (.out (π.pc code 24) (cvtsi2sdXmmR32Effect (π.pc code 24) 4 4 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .gpr 2, .mxcsr] []) (.reg (.mxcsr))) #v[67, 78, 69]
    (.letOp (n := 83) (.out (π.pc code 24) (cvtsi2sdXmmR32Effect (π.pc code 24) 4 4 2) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .gpr 2, .mxcsr] []) (.reg (.xmm 4))) #v[67, 78, 69]
    (.letOp (n := 84) (.exec (π.pc code 24) (FpMasked (fun s => s.RIP = (π.pc code 24))) (cvtsi2sdXmmR32Effect (π.pc code 24) 4 4 2) (Reg.operands [.xmm 4, .gpr 2, .mxcsr] [])) #v[67, 78, 69]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 74), (1, 80), (2, 78), (3, 3), (4, 4), (5, 5), (6, 59), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (25, 57), (26, 70), (27, 83), (28, 61), (31, 31), (32, 32), (39, 82), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (xorR32R32Effect (π.pc code 8) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (xorR32R32Effect (π.pc code 8) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 9) (cmpR32Imm32Effect (π.pc code 9) 6 6 0xfefffffe) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 58) (.out (π.pc code 9) (cmpR32Imm32Effect (π.pc code 9) 6 6 0xfefffffe) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 59) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR32Imm32Effect (π.pc code 9) 6 6 0xfefffffe) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movdR32XmmEffect (π.pc code 0) 4 0 0) (EffectPart.reads (.reg (.gpr 0)) [.xmm 0] []) (.reg (.gpr 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movdR32XmmEffect (π.pc code 0) 4 0 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 1) (movdR32XmmEffect (π.pc code 1) 4 2 1) (EffectPart.reads (.reg (.gpr 2)) [.xmm 1] []) (.reg (.gpr 2))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movdR32XmmEffect (π.pc code 1) 4 2 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 59) (.out (π.pc code 2) (movapsXmmXmmEffect (π.pc code 2) 3 3 1) (EffectPart.reads (.reg (.xmm 3)) [.xmm 1] []) (.reg (.xmm 3))) #v[24]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movapsXmmXmmEffect (π.pc code 2) 3 3 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 61) (.out (π.pc code 3) (leaR32Effect (π.pc code 3) 3 1 (.sib 2 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2, .gpr 2] []) (.reg (.gpr 1))) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (leaR32Effect (π.pc code 3) 3 1 (.sib 2 (some 2) 0 .none)) (Reg.operands [.gpr 2, .gpr 2] [])) #v[57, 57]
    (.letOp (n := 63) (.out (π.pc code 4) (leaR32Effect (π.pc code 4) 6 7 (.base 0 (.d32 0xff800000))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR32Effect (π.pc code 4) 6 7 (.base 0 (.d32 0xff800000))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 5) (leaR32Effect (π.pc code 5) 3 6 (.base 1 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 1] []) (.reg (.gpr 6))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (leaR32Effect (π.pc code 5) 3 6 (.base 1 (.d8 0xff))) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 6) (cmpR32Imm32Effect (π.pc code 6) 6 7 0x7effffff) (EffectPart.reads (.flag .CF) [.gpr 7] []) (.flag .CF)) #v[63]
    (.letOp (n := 68) (.out (π.pc code 6) (cmpR32Imm32Effect (π.pc code 6) 6 7 0x7effffff) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[63]
    (.letOp (n := 69) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (cmpR32Imm32Effect (π.pc code 6) 6 7 0x7effffff) (Reg.operands [.gpr 7] [])) #v[63]
    (.letOp (n := 70) (.pure (condOp 7)) #v[67, 68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 7, RegMap.args [(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 1, RegMap.args [(0, 55), (1, 61), (2, 57), (3, 3), (4, 4), (5, 5), (6, 65), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 59), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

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

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"powf", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x407ce5 : Nat := 0
noncomputable abbrev block_0x407d08 : Nat := 1
noncomputable abbrev block_0x407d16 : Nat := 2
noncomputable abbrev block_0x407d56 : Nat := 3
noncomputable abbrev block_0x407d92 : Nat := 4
noncomputable abbrev block_0x407dd9 : Nat := 5
noncomputable abbrev block_0x407e1a : Nat := 6
noncomputable abbrev block_0x407e4c : Nat := 7
noncomputable abbrev block_0x407e54 : Nat := 8
noncomputable abbrev block_0x407e64 : Nat := 9
noncomputable abbrev block_0x407e6e : Nat := 10
noncomputable abbrev block_0x407e79 : Nat := 11
noncomputable abbrev block_0x407e94 : Nat := 12
noncomputable abbrev block_0x407e9c : Nat := 13
noncomputable abbrev block_0x407ea5 : Nat := 14
noncomputable abbrev block_0x407ead : Nat := 15
noncomputable abbrev block_0x407ebc : Nat := 16
noncomputable abbrev block_0x407ed1 : Nat := 17
noncomputable abbrev block_0x407ed9 : Nat := 18
noncomputable abbrev block_0x407ee4 : Nat := 19
noncomputable abbrev block_0x407eec : Nat := 20
noncomputable abbrev block_0x407ef6 : Nat := 21
noncomputable abbrev block_0x407efb : Nat := 22
noncomputable abbrev block_0x407f03 : Nat := 23
noncomputable abbrev block_0x407f07 : Nat := 24
noncomputable abbrev block_0x407f08 : Nat := 25
noncomputable abbrev block_0x407f18 : Nat := 26
noncomputable abbrev block_0x407f2d : Nat := 27
noncomputable abbrev block_0x407f31 : Nat := 28
noncomputable abbrev block_0x407f3a : Nat := 29
noncomputable abbrev block_0x407f53 : Nat := 30
noncomputable abbrev block_0x407f60 : Nat := 31
noncomputable abbrev block_0x407f68 : Nat := 32
noncomputable abbrev block_0x407f7f : Nat := 33
noncomputable abbrev block_0x407f8a : Nat := 34
noncomputable abbrev block_0x407f94 : Nat := 35
noncomputable abbrev block_0x407f99 : Nat := 36
noncomputable abbrev block_0x407fa3 : Nat := 37
noncomputable abbrev block_0x407fb5 : Nat := 38
noncomputable abbrev block_0x407fba : Nat := 39
noncomputable abbrev block_0x407fbf : Nat := 40

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 41 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 41 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.powf
