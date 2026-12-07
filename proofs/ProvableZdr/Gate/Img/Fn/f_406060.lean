/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Inc
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_406060

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x55, 0x41, 0x56, 0x53, 0x48, 0x83, 0xEC, 0x20, 0x49, 0x89, 0xF6, 0x48, 0x89, 0xFB, 0x48, 0x8D,
    0x7C, 0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x80, 0x7C, 0x24, 0x08, 0x01, 0x75, 0x07, 0x0F,
    0xB6, 0x44, 0x24, 0x09, 0xEB, 0x27, 0xB0, 0x03, 0x80, 0x7C, 0x24, 0x10, 0x03, 0x75, 0x1E, 0x48,
    0x8B, 0x44, 0x24, 0x18, 0x49, 0x8B, 0x56, 0x08, 0x49, 0x8B, 0x7E, 0x10, 0x48, 0x89, 0xD1, 0x48,
    0x29, 0xF9, 0x48, 0x39, 0xC8, 0x76, 0x17, 0xC6, 0x43, 0x08, 0x01, 0xEB, 0x03, 0x88, 0x43, 0x08,
    0x31, 0xC9, 0x48, 0x89, 0x0B, 0x48, 0x83, 0xC4, 0x20, 0x5B, 0x41, 0x5E, 0x5D, 0xC3, 0x48, 0x89,
    0xFE, 0x48, 0x01, 0xC6, 0x0F, 0x82, 0xD4, 0x01, 0x00, 0x00, 0x48, 0x39, 0xD6, 0x0F, 0x87, 0xCB,
    0x01, 0x00, 0x00, 0x4D, 0x8B, 0x06, 0x49, 0x8D, 0x0C, 0x38, 0x49, 0x89, 0x76, 0x10, 0x31, 0xD2,
    0x48, 0x89, 0xC6, 0x48, 0x83, 0xEE, 0x0F, 0x48, 0x0F, 0x43, 0xD6, 0x48, 0x85, 0xC0, 0x0F, 0x84,
    0x98, 0x01, 0x00, 0x00, 0x49, 0x8D, 0x34, 0x38, 0x48, 0x83, 0xC6, 0x07, 0x48, 0x83, 0xE6, 0xF8,
    0x48, 0x29, 0xCE, 0x4C, 0x01, 0xC7, 0x48, 0x83, 0xC7, 0x08, 0x45, 0x31, 0xC0, 0x49, 0xB9, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x46, 0x0F, 0xB6, 0x14, 0x01, 0x45, 0x84, 0xD2, 0x78, 0x56, 0x41, 0x89, 0xF2, 0x45, 0x29, 0xC2,
    0x41, 0xF6, 0xC2, 0x07, 0x0F, 0x85, 0x46, 0x01, 0x00, 0x00, 0xEB, 0x08, 0x0F, 0x1F, 0x40, 0x00,
    0x49, 0x83, 0xC0, 0x10, 0x49, 0x39, 0xD0, 0x73, 0x0E, 0x4E, 0x8B, 0x14, 0x07, 0x4E, 0x0B, 0x54,
    0x07, 0xF8, 0x4D, 0x85, 0xCA, 0x74, 0xE9, 0x49, 0x39, 0xC0, 0x0F, 0x83, 0x23, 0x01, 0x00, 0x00,
    0x42, 0x80, 0x3C, 0x01, 0x00, 0x0F, 0x88, 0x18, 0x01, 0x00, 0x00, 0x49, 0xFF, 0xC0, 0x4C, 0x39,
    0xC0, 0x75, 0xED, 0xE9, 0x14, 0x01, 0x00, 0x00, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x45, 0x0F, 0xB6, 0x9A, 0x4F, 0x71, 0x40, 0x00, 0x41, 0x83, 0xFB, 0x04, 0x74, 0x47, 0x41, 0x83,
    0xFB, 0x03, 0x74, 0x12, 0x41, 0x83, 0xFB, 0x02, 0x0F, 0x85, 0xF7, 0x00, 0x00, 0x00, 0x49, 0xFF,
    0xC0, 0xE9, 0x97, 0x00, 0x00, 0x00, 0x4D, 0x8D, 0x58, 0x01, 0x49, 0x39, 0xC3, 0x0F, 0x83, 0xE2,
    0x00, 0x00, 0x00, 0x46, 0x0F, 0xB6, 0x1C, 0x19, 0x49, 0x81, 0xFA, 0xE0, 0x00, 0x00, 0x00, 0x74,
    0x43, 0x41, 0x81, 0xFA, 0xED, 0x00, 0x00, 0x00, 0x75, 0x55, 0x41, 0x80, 0xFB, 0x9F, 0x7E, 0x69,
    0xE9, 0xC0, 0x00, 0x00, 0x00, 0x4D, 0x8D, 0x58, 0x01, 0x49, 0x39, 0xC3, 0x0F, 0x83, 0xB3, 0x00,
    0x00, 0x00, 0x46, 0x0F, 0xB6, 0x1C, 0x19, 0x49, 0x81, 0xFA, 0xF0, 0x00, 0x00, 0x00, 0x74, 0x23,
    0x41, 0x81, 0xFA, 0xF4, 0x00, 0x00, 0x00, 0x75, 0x52, 0x41, 0x80, 0xFB, 0x8F, 0x7E, 0x5C, 0xE9,
    0x91, 0x00, 0x00, 0x00, 0x41, 0x80, 0xE3, 0xE0, 0x41, 0x80, 0xFB, 0xA0, 0x74, 0x2B, 0xE9, 0x82,
    0x00, 0x00, 0x00, 0x41, 0x80, 0xC3, 0x70, 0x41, 0x80, 0xFB, 0x30, 0x72, 0x3E, 0xEB, 0x76, 0x41,
    0x8D, 0x6A, 0x1F, 0x40, 0x80, 0xFD, 0x0C, 0x72, 0x0A, 0x41, 0x80, 0xE2, 0xFE, 0x41, 0x80, 0xFA,
    0xEE, 0x75, 0x62, 0x41, 0x80, 0xFB, 0xC0, 0x7D, 0x5C, 0x49, 0x83, 0xC0, 0x02, 0x49, 0x39, 0xC0,
    0x73, 0x53, 0x42, 0x80, 0x3C, 0x01, 0xBF, 0x7E, 0x37, 0xEB, 0x4A, 0x41, 0x80, 0xC2, 0x0F, 0x41,
    0x80, 0xFA, 0x02, 0x77, 0x40, 0x41, 0x80, 0xFB, 0xC0, 0x7D, 0x3A, 0x4D, 0x8D, 0x50, 0x02, 0x49,
    0x39, 0xC2, 0x73, 0x31, 0x42, 0x80, 0x3C, 0x11, 0xBF, 0x7F, 0x2A, 0x49, 0x83, 0xC0, 0x03, 0x49,
    0x39, 0xC0, 0x73, 0x21, 0x42, 0x80, 0x3C, 0x01, 0xC0, 0x7D, 0x1A, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x49, 0xFF, 0xC0, 0x49, 0x39, 0xC0, 0x0F, 0x82, 0x94, 0xFE, 0xFF, 0xFF, 0x48, 0x89, 0x43, 0x08,
    0xE9, 0x1D, 0xFE, 0xFF, 0xFF, 0xC6, 0x43, 0x08, 0x02, 0xE9, 0x12, 0xFE, 0xFF, 0xFF, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 1), (0x1, 2), (0x3, 1), (0x4, 4), (0x8, 3), (0xb, 3), (0xe, 5), (0x13, 5),
    (0x18, 5), (0x1d, 2), (0x1f, 5), (0x24, 2), (0x26, 2), (0x28, 5), (0x2d, 2), (0x2f, 5),
    (0x34, 4), (0x38, 4), (0x3c, 3), (0x3f, 3), (0x42, 3), (0x45, 2), (0x47, 4), (0x4b, 2),
    (0x4d, 3), (0x50, 2), (0x52, 3), (0x55, 4), (0x59, 1), (0x5a, 2), (0x5c, 1), (0x5d, 1),
    (0x5e, 3), (0x61, 3), (0x64, 6), (0x6a, 3), (0x6d, 6), (0x73, 3), (0x76, 4), (0x7a, 4),
    (0x7e, 2), (0x80, 3), (0x83, 4), (0x87, 4), (0x8b, 3), (0x8e, 6), (0x94, 4), (0x98, 4),
    (0x9c, 4), (0xa0, 3), (0xa3, 3), (0xa6, 4), (0xaa, 3), (0xad, 10), (0xb7, 9), (0xc0, 5),
    (0xc5, 3), (0xc8, 2), (0xca, 3), (0xcd, 3), (0xd0, 4), (0xd4, 6), (0xda, 2), (0xe0, 4),
    (0xe4, 3), (0xe7, 2), (0xe9, 4), (0xed, 5), (0xf2, 3), (0xf5, 2), (0xf7, 3), (0xfa, 6),
    (0x100, 5), (0x105, 6), (0x10b, 3), (0x10e, 3), (0x111, 2), (0x113, 5), (0x120, 8), (0x128, 4),
    (0x12c, 2), (0x12e, 4), (0x132, 2), (0x134, 4), (0x138, 6), (0x13e, 3), (0x141, 5), (0x146, 4),
    (0x14a, 3), (0x14d, 6), (0x153, 5), (0x158, 7), (0x15f, 2), (0x161, 7), (0x168, 2), (0x16a, 4),
    (0x16e, 2), (0x170, 5), (0x175, 4), (0x179, 3), (0x17c, 6), (0x182, 5), (0x187, 7), (0x18e, 2),
    (0x190, 7), (0x197, 2), (0x199, 4), (0x19d, 2), (0x19f, 5), (0x1a4, 4), (0x1a8, 4), (0x1ac, 2),
    (0x1ae, 5), (0x1b3, 4), (0x1b7, 4), (0x1bb, 2), (0x1bd, 2), (0x1bf, 4), (0x1c3, 4), (0x1c7, 2),
    (0x1c9, 4), (0x1cd, 4), (0x1d1, 2), (0x1d3, 4), (0x1d7, 2), (0x1d9, 4), (0x1dd, 3), (0x1e0, 2),
    (0x1e2, 5), (0x1e7, 2), (0x1e9, 2), (0x1eb, 4), (0x1ef, 4), (0x1f3, 2), (0x1f5, 4), (0x1f9, 2),
    (0x1fb, 4), (0x1ff, 3), (0x202, 2), (0x204, 5), (0x209, 2), (0x20b, 4), (0x20f, 3), (0x212, 2),
    (0x214, 5), (0x219, 2), (0x21b, 5), (0x220, 3), (0x223, 3), (0x226, 6), (0x22c, 4), (0x230, 5),
    (0x235, 4), (0x239, 5), (0x23e, 5), (0x243, 10)]
  relocs := [⟨0x14, .plt32, "f_405e70", (-4)⟩, ⟨0x23f, .plt32, "f_405e40", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x4 (.node 0x13 (.node 0x2f (.node 0x5d (.node 0xe0
    (.node 0x1e0 .nil .nil) .nil) (.node 0x16a .nil .nil)) (.node 0x98 (.node 0x128
    (.node 0x212 .nil .nil) .nil) (.node 0x1ac .nil .nil))) (.node 0x4b (.node 0x7a (.node 0xfa
    (.node 0x1f9 .nil .nil) .nil) (.node 0x18e .nil .nil)) (.node 0xc0 (.node 0x146
    (.node 0x230 .nil .nil) .nil) (.node 0x1c7 .nil .nil)))) (.node 0x24 (.node 0x3f (.node 0x6a
    (.node 0xed (.node 0x1eb .nil .nil) .nil) (.node 0x179 .nil .nil)) (.node 0xa6 (.node 0x134
    (.node 0x220 .nil .nil) .nil) (.node 0x1bb .nil .nil))) (.node 0x55 (.node 0x87 (.node 0x10e
    (.node 0x204 .nil .nil) .nil) (.node 0x19d .nil .nil)) (.node 0xcd (.node 0x158
    (.node 0x243 .nil .nil) .nil) (.node 0x1d3 .nil .nil))))) (.node 0xb (.node 0x1d (.node 0x38
    (.node 0x61 (.node 0xe7 (.node 0x1e7 .nil .nil) .nil) (.node 0x170 .nil .nil)) (.node 0xa0
    (.node 0x12e (.node 0x219 .nil .nil) .nil) (.node 0x1b3 .nil .nil))) (.node 0x50 (.node 0x80
    (.node 0x105 (.node 0x1ff .nil .nil) .nil) (.node 0x197 .nil .nil)) (.node 0xc8 (.node 0x14d
    (.node 0x239 .nil .nil) .nil) (.node 0x1cd .nil .nil)))) (.node 0x28 (.node 0x45 (.node 0x73
    (.node 0xf5 (.node 0x1f3 .nil .nil) .nil) (.node 0x182 .nil .nil)) (.node 0xad (.node 0x13e
    (.node 0x226 .nil .nil) .nil) (.node 0x1bf .nil .nil))) (.node 0x5a (.node 0x8e (.node 0x113
    (.node 0x20b .nil .nil) .nil) (.node 0x1a4 .nil .nil)) (.node 0xd4 (.node 0x161 .nil .nil)
    (.node 0x1d9 .nil .nil)))))) (.node 0x3 (.node 0x8 (.node 0x18 (.node 0x34 (.node 0x5e
    (.node 0xe4 (.node 0x1e2 .nil .nil) .nil) (.node 0x16e .nil .nil)) (.node 0x9c (.node 0x12c
    (.node 0x214 .nil .nil) .nil) (.node 0x1ae .nil .nil))) (.node 0x4d (.node 0x7e (.node 0x100
    (.node 0x1fb .nil .nil) .nil) (.node 0x190 .nil .nil)) (.node 0xc5 (.node 0x14a
    (.node 0x235 .nil .nil) .nil) (.node 0x1c9 .nil .nil)))) (.node 0x26 (.node 0x42 (.node 0x6d
    (.node 0xf2 (.node 0x1ef .nil .nil) .nil) (.node 0x17c .nil .nil)) (.node 0xaa (.node 0x138
    (.node 0x223 .nil .nil) .nil) (.node 0x1bd .nil .nil))) (.node 0x59 (.node 0x8b (.node 0x111
    (.node 0x209 .nil .nil) .nil) (.node 0x19f .nil .nil)) (.node 0xd0 (.node 0x15f .nil .nil)
    (.node 0x1d7 .nil .nil))))) (.node 0xe (.node 0x1f (.node 0x3c (.node 0x64 (.node 0xe9
    (.node 0x1e9 .nil .nil) .nil) (.node 0x175 .nil .nil)) (.node 0xa3 (.node 0x132
    (.node 0x21b .nil .nil) .nil) (.node 0x1b7 .nil .nil))) (.node 0x52 (.node 0x83 (.node 0x10b
    (.node 0x202 .nil .nil) .nil) (.node 0x199 .nil .nil)) (.node 0xca (.node 0x153
    (.node 0x23e .nil .nil) .nil) (.node 0x1d1 .nil .nil)))) (.node 0x2d (.node 0x47 (.node 0x76
    (.node 0xf7 (.node 0x1f5 .nil .nil) .nil) (.node 0x187 .nil .nil)) (.node 0xb7 (.node 0x141
    (.node 0x22c .nil .nil) .nil) (.node 0x1c3 .nil .nil))) (.node 0x5c (.node 0x94 (.node 0x120
    (.node 0x20f .nil .nil) .nil) (.node 0x1a8 .nil .nil)) (.node 0xda (.node 0x168 .nil .nil)
    (.node 0x1dd .nil .nil)))))))
  firsts := (.node 0x0 (.node 0x8 (.node 0xc (.node 0x19 (.node 0x3e (.node 0x61 .nil .nil)
    (.node 0x82 .nil .nil)) (.node 0x4e (.node 0x71 .nil .nil) (.node 0x93 .nil .nil)))
    (.node 0x25 (.node 0x46 (.node 0x6a .nil .nil) (.node 0x8b .nil .nil)) (.node 0x57
    (.node 0x7b .nil .nil) (.node 0x9a .nil .nil)))) (.node 0x16 (.node 0x20 (.node 0x40
    (.node 0x65 .nil .nil) (.node 0x86 .nil .nil)) (.node 0x53 (.node 0x75 .nil .nil)
    (.node 0x96 .nil .nil))) (.node 0x37 (.node 0x4a (.node 0x6d .nil .nil)
    (.node 0x90 .nil .nil)) (.node 0x5d (.node 0x7e .nil .nil) .nil)))) (.node 0xa (.node 0xf
    (.node 0x1a (.node 0x3f (.node 0x62 .nil .nil) (.node 0x83 .nil .nil)) (.node 0x51
    (.node 0x74 .nil .nil) (.node 0x94 .nil .nil))) (.node 0x2e (.node 0x48 (.node 0x6c .nil .nil)
    (.node 0x8d .nil .nil)) (.node 0x5a (.node 0x7d .nil .nil) (.node 0x9b .nil .nil))))
    (.node 0x18 (.node 0x23 (.node 0x42 (.node 0x68 .nil .nil) (.node 0x88 .nil .nil)) (.node 0x55
    (.node 0x78 .nil .nil) (.node 0x98 .nil .nil))) (.node 0x3a (.node 0x4d (.node 0x70 .nil .nil)
    (.node 0x92 .nil .nil)) (.node 0x5f (.node 0x80 .nil .nil) .nil)))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 1] (.node [2] (.node [0]
    (.node [0] .nil .nil) (.node [0] .nil .nil)) (.node [2, 2, 1] (.node [2, 2, 1] .nil .nil)
    (.node [2] .nil .nil))) (.node [2, 2, 1, 2, 2, 3, 2, 2, 1] (.node [2, 1]
    (.node [4, 1] .nil .nil) (.node [4, 1] .nil .nil)) (.node [2, 2, 1] (.node [3, 1] .nil .nil)
    (.node [3] .nil .nil)))) (.node [1, 0] (.node [2, 3, 1] (.node [2, 1]
    (.node [2, 2, 1] .nil .nil) (.node [3, 1] .nil .nil)) (.node [2, 1]
    (.node [2, 2, 1] .nil .nil) (.node [1, 0] .nil .nil))) (.node [2, 2, 1] (.node [2, 2, 1]
    (.node [2, 2, 1] .nil .nil) (.node [3, 1] .nil .nil)) (.node [2, 1]
    (.node [2, 1] .nil .nil) .nil)))) (.node [2, 0] (.node [2, 2, 2, 2, 2, 3, 1]
    (.node [1, 2, 3, 3, 3, 3] (.node [2] (.node [2, 2, 1] .nil .nil) (.node [2, 3, 1] .nil .nil))
    (.node [2, 1] (.node [0] .nil .nil) (.node [2, 1] .nil .nil)))
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 1] (.node [0] .nil .nil)
    (.node [2, 2, 1] .nil .nil)) (.node [2, 2, 1] (.node [2] .nil .nil) (.node [1] .nil .nil))))
    (.node [1] (.node [3, 1] (.node [2, 2, 2, 1] (.node [2, 1] .nil .nil)
    (.node [2, 2, 1] .nil .nil)) (.node [2, 0] (.node [2, 2, 1] .nil .nil)
    (.node [1, 0] .nil .nil))) (.node [2, 2, 2, 1] (.node [0] (.node [0] .nil .nil)
    (.node [1] .nil .nil)) (.node [4, 1] (.node [4, 1] .nil .nil) .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0ffff (.node 0x6c00807fc0fffd (.node 0x6c00807fc0fffd (.node 0x6c00807fc0bfdd
    (.node 0x6c00807fc0bfdf (.node 0x6c00807fc0bfdd .nil .nil) (.node 0x6c00807fc0bfdd .nil .nil))
    (.node 0x6c00807fc0b7df (.node 0x6c00807fc0bfdf .nil .nil)
    (.node 0x6c00807fc0bfdf .nil .nil))) (.node 0x6c00807fc0fed9 (.node 0x6c00807fc0bfdf
    (.node 0x6c00807fc0bfdf .nil .nil) (.node 0x6c00807fc0bfdf .nil .nil)) (.node 0x6c00807fc0b7df
    (.node 0x6c00807fc0bfdf .nil .nil) (.node 0x6c00807fc0ffff .nil .nil))))
    (.node 0x6c00807fc0bfdd (.node 0x6c00807fc0ffbf (.node 0x6c00807fc0bfdf
    (.node 0x6c00807fc0bfdf .nil .nil) (.node 0x6c00807fc0bfdf .nil .nil)) (.node 0x6c00807fc0bfdf
    (.node 0x6c00807fc0bfdf .nil .nil) (.node 0x6c00807fc0bfdf .nil .nil)))
    (.node 0x6c00807fc0bbdf (.node 0x6c00807fc0bfdf (.node 0x6c00807fc0bfdf .nil .nil)
    (.node 0x6c00807fc0bfdf .nil .nil)) (.node 0x6c00807fc0bfdf
    (.node 0x6c00807fc0bfdf .nil .nil) .nil)))) (.node 0x6c00807fc0bfdc (.node 0x6c00807fc0ff78
    (.node 0x6c00807fc0bfdf (.node 0x6c00807fc0bfdf (.node 0x6c00807fc0b7df .nil .nil)
    (.node 0x6c00807fc0bfdf .nil .nil)) (.node 0x6c00807fc0bfdf (.node 0x6c00807fc0bfdd .nil .nil)
    (.node 0x6c00807fc0bfdf .nil .nil))) (.node 0x6c00807fc0b99f (.node 0x6c00807fc0bfdf
    (.node 0x6c00807fc0bfdd .nil .nil) (.node 0x6c00807fc0bfdf .nil .nil)) (.node 0x6c00807fc0bfdf
    (.node 0x6c00807fc0bfdf .nil .nil) (.node 0x0 .nil .nil)))) (.node 0x6c00807fc0bfdd
    (.node 0x6c00807fc0ffff (.node 0x6c00807fc0bbdf (.node 0x6c00807fc0bfdf .nil .nil)
    (.node 0x6c00807fc0bbdf .nil .nil)) (.node 0x6c00807fc0bfdf (.node 0x6c00807fc0bfdf .nil .nil)
    (.node 0x6c00807fc0bfdd .nil .nil))) (.node 0x6c00807fc0bbdf (.node 0x6c00807fc0bfdf
    (.node 0x6c00807fc0bfdd .nil .nil) (.node 0x6c00807fc0bfdf .nil .nil)) (.node 0x6c00807fc0bfdf
    (.node 0x6c00807fc0bfdf .nil .nil) .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b60 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 155)

@[cfg_block] noncomputable def b59 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 154) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 155)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 154) (ForAllInputs (DataPushPre (π.pc code 154))) (callEffect (fun _ => (π.sym "f_405e40")) (π.pc code 155)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 155⟩) #v[]
    (.terminate (.call ⟨.fn "f_405e40", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 60, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b58 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 152) (ForAllInputs (DataStorePre (π.pc code 152) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 152) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 152) (.base 3 (.d8 0x8)) 0x2) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b57 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 150) (ForAllInputs (DataStorePre (π.pc code 150) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 150) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 150) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b56 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 148) (cmpR64R64Effect (π.pc code 148) 8 0) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 0] []) (.flag .CF)) #v[8, 0]
    (.letOp (n := 56) (.exec (π.pc code 148) (fun s => s.RIP = (π.pc code 148)) (cmpR64R64Effect (π.pc code 148) 8 0) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 0]
    (.letOp (n := 57) (.pure (condOp 2)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 57, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b55 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 147) (incR64Effect (π.pc code 147) 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 147) (fun s => s.RIP = (π.pc code 147)) (incR64Effect (π.pc code 147) 8) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[8]
    (.terminate (.br ⟨.local 56, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b54 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 146) (fun s => s.RIP = (π.pc code 146)) (fun _ => nopEffect (π.pc code 146) 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 55, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b53 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 144) (cmpM8Imm8Effect (π.pc code 144) 5 (.sib 1 (some 8) 0 .none) 0xc0) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 8] []) (.flag .SF)) #v[1, 8]
    (.letOp (n := 56) (.out (π.pc code 144) (cmpM8Imm8Effect (π.pc code 144) 5 (.sib 1 (some 8) 0 .none) 0xc0) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 8] []) (.flag .OF)) #v[1, 8]
    (.letOp (n := 57) (.exec (π.pc code 144) (ForAllInputs (DataLoadPre (π.pc code 144) (fun s => AddrMode.addr (.sib 1 (some 8) 0 .none) s ((π.pc code 144) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 144) 5 (.sib 1 (some 8) 0 .none) 0xc0) (Reg.operands [.gpr 1, .gpr 8] [])) #v[1, 8]
    (.letOp (n := 58) (.pure (condOp 13)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 54, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b52 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 141) (addR64Imm8Effect (π.pc code 141) 8 0x3) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (addR64Imm8Effect (π.pc code 141) 8 0x3) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 142) (cmpR64R64Effect (π.pc code 142) 8 0) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 0] []) (.flag .CF)) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 142) (fun s => s.RIP = (π.pc code 142)) (cmpR64R64Effect (π.pc code 142) 8 0) (Reg.operands [.gpr 8, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 53, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b51 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 139) (cmpM8Imm8Effect (π.pc code 139) 5 (.sib 1 (some 10) 0 .none) 0xbf) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 10] []) (.flag .ZF)) #v[1, 10]
    (.letOp (n := 56) (.out (π.pc code 139) (cmpM8Imm8Effect (π.pc code 139) 5 (.sib 1 (some 10) 0 .none) 0xbf) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 10] []) (.flag .SF)) #v[1, 10]
    (.letOp (n := 57) (.out (π.pc code 139) (cmpM8Imm8Effect (π.pc code 139) 5 (.sib 1 (some 10) 0 .none) 0xbf) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 10] []) (.flag .OF)) #v[1, 10]
    (.letOp (n := 58) (.exec (π.pc code 139) (ForAllInputs (DataLoadPre (π.pc code 139) (fun s => AddrMode.addr (.sib 1 (some 10) 0 .none) s ((π.pc code 139) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 139) 5 (.sib 1 (some 10) 0 .none) 0xbf) (Reg.operands [.gpr 1, .gpr 10] [])) #v[1, 10]
    (.letOp (n := 59) (.pure (condOp 15)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 52, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b50 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 136) (leaR64Effect (π.pc code 136) 10 (.base 8 (.d8 0x2))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 8] []) (.reg (.gpr 10))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 136) (fun s => s.RIP = (π.pc code 136)) (leaR64Effect (π.pc code 136) 10 (.base 8 (.d8 0x2))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 137) (cmpR64R64Effect (π.pc code 137) 10 0) (EffectPart.reads (.flag .CF) [.gpr 10, .gpr 0] []) (.flag .CF)) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (cmpR64R64Effect (π.pc code 137) 10 0) (Reg.operands [.gpr 10, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 51, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b49 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 134) (cmpR8Imm8Effect (π.pc code 134) 4 11 0xc0) (EffectPart.reads (.flag .SF) [.gpr 11] []) (.flag .SF)) #v[11]
    (.letOp (n := 56) (.out (π.pc code 134) (cmpR8Imm8Effect (π.pc code 134) 4 11 0xc0) (EffectPart.reads (.flag .OF) [.gpr 11] []) (.flag .OF)) #v[11]
    (.letOp (n := 57) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (cmpR8Imm8Effect (π.pc code 134) 4 11 0xc0) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 58) (.pure (condOp 13)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 50, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b48 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 131) (addR8Imm8Effect (π.pc code 131) 4 10 0xf) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (addR8Imm8Effect (π.pc code 131) 4 10 0xf) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 132) (cmpR8Imm8Effect (π.pc code 132) 4 10 0x2) (EffectPart.reads (.flag .CF) [.gpr 10] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 132) (cmpR8Imm8Effect (π.pc code 132) 4 10 0x2) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (cmpR8Imm8Effect (π.pc code 132) 4 10 0x2) (Reg.operands [.gpr 10] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 49, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b47 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 58, RegMap.args (entryMap (live 47)) 55⟩)

@[cfg_block] noncomputable def b46 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 128) (cmpM8Imm8Effect (π.pc code 128) 5 (.sib 1 (some 8) 0 .none) 0xbf) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 8] []) (.flag .ZF)) #v[1, 8]
    (.letOp (n := 56) (.out (π.pc code 128) (cmpM8Imm8Effect (π.pc code 128) 5 (.sib 1 (some 8) 0 .none) 0xbf) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 8] []) (.flag .SF)) #v[1, 8]
    (.letOp (n := 57) (.out (π.pc code 128) (cmpM8Imm8Effect (π.pc code 128) 5 (.sib 1 (some 8) 0 .none) 0xbf) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 8] []) (.flag .OF)) #v[1, 8]
    (.letOp (n := 58) (.exec (π.pc code 128) (ForAllInputs (DataLoadPre (π.pc code 128) (fun s => AddrMode.addr (.sib 1 (some 8) 0 .none) s ((π.pc code 128) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 128) 5 (.sib 1 (some 8) 0 .none) 0xbf) (Reg.operands [.gpr 1, .gpr 8] [])) #v[1, 8]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 55, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 47, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b45 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 126) (cmpR64R64Effect (π.pc code 126) 8 0) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 0] []) (.flag .CF)) #v[8, 0]
    (.letOp (n := 56) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (cmpR64R64Effect (π.pc code 126) 8 0) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 0]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 46, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b44 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 125) (addR64Imm8Effect (π.pc code 125) 8 0x2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (addR64Imm8Effect (π.pc code 125) 8 0x2) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b43 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 123) (cmpR8Imm8Effect (π.pc code 123) 4 11 0xc0) (EffectPart.reads (.flag .SF) [.gpr 11] []) (.flag .SF)) #v[11]
    (.letOp (n := 56) (.out (π.pc code 123) (cmpR8Imm8Effect (π.pc code 123) 4 11 0xc0) (EffectPart.reads (.flag .OF) [.gpr 11] []) (.flag .OF)) #v[11]
    (.letOp (n := 57) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (cmpR8Imm8Effect (π.pc code 123) 4 11 0xc0) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 58) (.pure (condOp 13)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b42 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 120) (andR8Imm8Effect (π.pc code 120) 4 10 0xfe) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10] []) (.reg (.gpr 10))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (andR8Imm8Effect (π.pc code 120) 4 10 0xfe) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 121) (cmpR8Imm8Effect (π.pc code 121) 4 10 0xee) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (cmpR8Imm8Effect (π.pc code 121) 4 10 0xee) (Reg.operands [.gpr 10] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 43, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b41 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 117) (leaR32Effect (π.pc code 117) 4 5 (.base 10 (.d8 0x1f))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 10] []) (.reg (.gpr 5))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (leaR32Effect (π.pc code 117) 4 5 (.base 10 (.d8 0x1f))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 118) (cmpR8Imm8Effect (π.pc code 118) 4 5 0xc) (EffectPart.reads (.flag .CF) [.gpr 5] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (cmpR8Imm8Effect (π.pc code 118) 4 5 0xc) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 2)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 43, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 42, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b40 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 58, RegMap.args (entryMap (live 40)) 55⟩)

@[cfg_block] noncomputable def b39 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 113) (addR8Imm8Effect (π.pc code 113) 4 11 0x70) (EffectPart.reads (.reg (.gpr 11)) [.gpr 11] []) (.reg (.gpr 11))) #v[11]
    (.letOp (n := 56) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (addR8Imm8Effect (π.pc code 113) 4 11 0x70) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 57) (.out (π.pc code 114) (cmpR8Imm8Effect (π.pc code 114) 4 11 0x30) (EffectPart.reads (.flag .CF) [.gpr 11] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (cmpR8Imm8Effect (π.pc code 114) 4 11 0x30) (Reg.operands [.gpr 11] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 2)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 50, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 40, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b38 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 58, RegMap.args (entryMap (live 38)) 55⟩)

@[cfg_block] noncomputable def b37 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 109) (andR8Imm8Effect (π.pc code 109) 4 11 0xe0) (EffectPart.reads (.reg (.gpr 11)) [.gpr 11] []) (.reg (.gpr 11))) #v[11]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (andR8Imm8Effect (π.pc code 109) 4 11 0xe0) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 57) (.out (π.pc code 110) (cmpR8Imm8Effect (π.pc code 110) 4 11 0xa0) (EffectPart.reads (.flag .ZF) [.gpr 11] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (cmpR8Imm8Effect (π.pc code 110) 4 11 0xa0) (Reg.operands [.gpr 11] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b36 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 58, RegMap.args (entryMap (live 36)) 55⟩)

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (cmpR8Imm8Effect (π.pc code 106) 4 11 0x8f) (EffectPart.reads (.flag .ZF) [.gpr 11] []) (.flag .ZF)) #v[11]
    (.letOp (n := 56) (.out (π.pc code 106) (cmpR8Imm8Effect (π.pc code 106) 4 11 0x8f) (EffectPart.reads (.flag .SF) [.gpr 11] []) (.flag .SF)) #v[11]
    (.letOp (n := 57) (.out (π.pc code 106) (cmpR8Imm8Effect (π.pc code 106) 4 11 0x8f) (EffectPart.reads (.flag .OF) [.gpr 11] []) (.flag .OF)) #v[11]
    (.letOp (n := 58) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (cmpR8Imm8Effect (π.pc code 106) 4 11 0x8f) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 50, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 36, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 104) (cmpR32Imm32Effect (π.pc code 104) 7 10 0xf4) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (cmpR32Imm32Effect (π.pc code 104) 7 10 0xf4) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 48, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 101) (movzxR32M8Effect (π.pc code 101) 5 11 (.sib 1 (some 11) 0 .none)) (EffectPart.reads (.reg (.gpr 11)) [.gpr 1, .gpr 11] []) (.reg (.gpr 11))) #v[1, 11]
    (.letOp (n := 56) (.exec (π.pc code 101) (ForAllInputs (DataLoadPre (π.pc code 101) (fun s => AddrMode.addr (.sib 1 (some 11) 0 .none) s ((π.pc code 101) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 101) 5 11 (.sib 1 (some 11) 0 .none)) (Reg.operands [.gpr 1, .gpr 11] [])) #v[1, 11]
    (.letOp (n := 57) (.out (π.pc code 102) (cmpR64Imm32Effect (π.pc code 102) 10 0xf0) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (cmpR64Imm32Effect (π.pc code 102) 10 0xf0) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 39, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 98) (leaR64Effect (π.pc code 98) 11 (.base 8 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 8] []) (.reg (.gpr 11))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (leaR64Effect (π.pc code 98) 11 (.base 8 (.d8 0x1))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 99) (cmpR64R64Effect (π.pc code 99) 11 0) (EffectPart.reads (.flag .CF) [.gpr 11, .gpr 0] []) (.flag .CF)) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (cmpR64R64Effect (π.pc code 99) 11 0) (Reg.operands [.gpr 11, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 33, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b31 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 58, RegMap.args (entryMap (live 31)) 55⟩)

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (cmpR8Imm8Effect (π.pc code 95) 4 11 0x9f) (EffectPart.reads (.flag .ZF) [.gpr 11] []) (.flag .ZF)) #v[11]
    (.letOp (n := 56) (.out (π.pc code 95) (cmpR8Imm8Effect (π.pc code 95) 4 11 0x9f) (EffectPart.reads (.flag .SF) [.gpr 11] []) (.flag .SF)) #v[11]
    (.letOp (n := 57) (.out (π.pc code 95) (cmpR8Imm8Effect (π.pc code 95) 4 11 0x9f) (EffectPart.reads (.flag .OF) [.gpr 11] []) (.flag .OF)) #v[11]
    (.letOp (n := 58) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (cmpR8Imm8Effect (π.pc code 95) 4 11 0x9f) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 44, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (cmpR32Imm32Effect (π.pc code 93) 7 10 0xed) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (cmpR32Imm32Effect (π.pc code 93) 7 10 0xed) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 41, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 90) (movzxR32M8Effect (π.pc code 90) 5 11 (.sib 1 (some 11) 0 .none)) (EffectPart.reads (.reg (.gpr 11)) [.gpr 1, .gpr 11] []) (.reg (.gpr 11))) #v[1, 11]
    (.letOp (n := 56) (.exec (π.pc code 90) (ForAllInputs (DataLoadPre (π.pc code 90) (fun s => AddrMode.addr (.sib 1 (some 11) 0 .none) s ((π.pc code 90) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 90) 5 11 (.sib 1 (some 11) 0 .none)) (Reg.operands [.gpr 1, .gpr 11] [])) #v[1, 11]
    (.letOp (n := 57) (.out (π.pc code 91) (cmpR64Imm32Effect (π.pc code 91) 10 0xe0) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[10]
    (.letOp (n := 58) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (cmpR64Imm32Effect (π.pc code 91) 10 0xe0) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 37, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 87) (leaR64Effect (π.pc code 87) 11 (.base 8 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 8] []) (.reg (.gpr 11))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (leaR64Effect (π.pc code 87) 11 (.base 8 (.d8 0x1))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 88) (cmpR64R64Effect (π.pc code 88) 11 0) (EffectPart.reads (.flag .CF) [.gpr 11, .gpr 0] []) (.flag .CF)) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (cmpR64R64Effect (π.pc code 88) 11 0) (Reg.operands [.gpr 11, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 85) (incR64Effect (π.pc code 85) 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (incR64Effect (π.pc code 85) 8) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[8]
    (.terminate (.br ⟨.local 45, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (cmpR32Imm8Effect (π.pc code 83) 4 11 0x2) (EffectPart.reads (.flag .ZF) [.gpr 11] []) (.flag .ZF)) #v[11]
    (.letOp (n := 56) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (cmpR32Imm8Effect (π.pc code 83) 4 11 0x2) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 58, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (cmpR32Imm8Effect (π.pc code 81) 4 11 0x3) (EffectPart.reads (.flag .ZF) [.gpr 11] []) (.flag .ZF)) #v[11]
    (.letOp (n := 56) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (cmpR32Imm8Effect (π.pc code 81) 4 11 0x3) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 78) (movzxR32M8Effect (π.pc code 78) 8 11 (.base 10 (.d32 0x40714f))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 10] []) (.reg (.gpr 11))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 78) (ForAllInputs (DataLoadPre (π.pc code 78) (fun s => AddrMode.addr (.base 10 (.d32 0x40714f)) s ((π.pc code 78) + BitVec.ofNat 64 8)) 1)) (movzxR32M8Effect (π.pc code 78) 8 11 (.base 10 (.d32 0x40714f))) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 79) (cmpR32Imm8Effect (π.pc code 79) 4 11 0x4) (EffectPart.reads (.flag .ZF) [.gpr 11] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (cmpR32Imm8Effect (π.pc code 79) 4 11 0x4) (Reg.operands [.gpr 11] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 32, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b22 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 57, RegMap.args (entryMap (live 22)) 55⟩)

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (incR64Effect (π.pc code 74) 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (incR64Effect (π.pc code 74) 8) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 75) (cmpR64R64Effect (π.pc code 75) 0 8) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 8] []) (.flag .ZF)) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (cmpR64R64Effect (π.pc code 75) 0 8) (Reg.operands [.gpr 0, .gpr 8] [])) #v[0, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (cmpM8Imm8Effect (π.pc code 72) 5 (.sib 1 (some 8) 0 .none) 0x0) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 8] []) (.flag .SF)) #v[1, 8]
    (.letOp (n := 56) (.exec (π.pc code 72) (ForAllInputs (DataLoadPre (π.pc code 72) (fun s => AddrMode.addr (.sib 1 (some 8) 0 .none) s ((π.pc code 72) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 72) 5 (.sib 1 (some 8) 0 .none) 0x0) (Reg.operands [.gpr 1, .gpr 8] [])) #v[1, 8]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 56, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (cmpR64R64Effect (π.pc code 70) 8 0) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 0] []) (.flag .CF)) #v[8, 0]
    (.letOp (n := 56) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (cmpR64R64Effect (π.pc code 70) 8 0) (Reg.operands [.gpr 8, .gpr 0] [])) #v[8, 0]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 56, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (movR64M64Effect (π.pc code 66) 10 (.sib 7 (some 8) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 7, .gpr 8] []) (.reg (.gpr 10))) #v[7, 8]
    (.letOp (n := 56) (.exec (π.pc code 66) (ForAllInputs (DataLoadPre (π.pc code 66) (fun s => AddrMode.addr (.sib 7 (some 8) 0 .none) s ((π.pc code 66) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 66) 10 (.sib 7 (some 8) 0 .none)) (Reg.operands [.gpr 7, .gpr 8] [])) #v[7, 8]
    (.letOp (n := 57) (.out (π.pc code 67) (orR64M64Effect (π.pc code 67) 10 (.sib 7 (some 8) 0 (.d8 0xf8))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 7, .gpr 8] []) (.reg (.gpr 10))) #v[55, 7, 8]
    (.letOp (n := 58) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.sib 7 (some 8) 0 (.d8 0xf8)) s ((π.pc code 67) + BitVec.ofNat 64 5)) 8)) (orR64M64Effect (π.pc code 67) 10 (.sib 7 (some 8) 0 (.d8 0xf8))) (Reg.operands [.gpr 10, .gpr 7, .gpr 8] [])) #v[55, 7, 8]
    (.letOp (n := 59) (.out (π.pc code 68) (testR64R64Effect (π.pc code 68) 10 9) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 9] []) (.flag .ZF)) #v[57, 9]
    (.letOp (n := 60) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (testR64R64Effect (π.pc code 68) 10 9) (Reg.operands [.gpr 10, .gpr 9] [])) #v[57, 9]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (cmpR64R64Effect (π.pc code 64) 8 2) (EffectPart.reads (.flag .CF) [.gpr 8, .gpr 2] []) (.flag .CF)) #v[8, 2]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (cmpR64R64Effect (π.pc code 64) 8 2) (Reg.operands [.gpr 8, .gpr 2] [])) #v[8, 2]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 63) (addR64Imm8Effect (π.pc code 63) 8 0x10) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (addR64Imm8Effect (π.pc code 63) 8 0x10) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b15 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 17, RegMap.args (entryMap (live 15)) 55⟩)

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 58) (movR32R32Effect (π.pc code 58) 3 10 6) (EffectPart.reads (.reg (.gpr 10)) [.gpr 6] []) (.reg (.gpr 10))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR32R32Effect (π.pc code 58) 3 10 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 59) (subR32R32Effect (π.pc code 59) 3 10 8) (EffectPart.reads (.reg (.gpr 10)) [.gpr 10, .gpr 8] []) (.reg (.gpr 10))) #v[55, 8]
    (.letOp (n := 58) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (subR32R32Effect (π.pc code 59) 3 10 8) (Reg.operands [.gpr 10, .gpr 8] [])) #v[55, 8]
    (.letOp (n := 59) (.out (π.pc code 60) (testR8Imm8Effect (π.pc code 60) 10 0x7) (EffectPart.reads (.flag .ZF) [.gpr 10] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (testR8Imm8Effect (π.pc code 60) 10 0x7) (Reg.operands [.gpr 10] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 55, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 57), (11, 11), (12, 12), (13, 13), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movzxR32M8Effect (π.pc code 55) 5 10 (.sib 1 (some 8) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 1, .gpr 8] []) (.reg (.gpr 10))) #v[1, 8]
    (.letOp (n := 56) (.exec (π.pc code 55) (ForAllInputs (DataLoadPre (π.pc code 55) (fun s => AddrMode.addr (.sib 1 (some 8) 0 .none) s ((π.pc code 55) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 55) 5 10 (.sib 1 (some 8) 0 .none)) (Reg.operands [.gpr 1, .gpr 8] [])) #v[1, 8]
    (.letOp (n := 57) (.out (π.pc code 56) (testR8R8Effect (π.pc code 56) 3 10 10) (EffectPart.reads (.flag .SF) [.gpr 10, .gpr 10] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (testR8R8Effect (π.pc code 56) 3 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 8)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 55), (11, 11), (12, 12), (13, 13), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (leaR64Effect (π.pc code 46) 6 (.sib 8 (some 7) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 8, .gpr 7] []) (.reg (.gpr 6))) #v[8, 7]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (leaR64Effect (π.pc code 46) 6 (.sib 8 (some 7) 0 .none)) (Reg.operands [.gpr 8, .gpr 7] [])) #v[8, 7]
    (.letOp (n := 57) (.out (π.pc code 47) (addR64Imm8Effect (π.pc code 47) 6 0x7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (addR64Imm8Effect (π.pc code 47) 6 0x7) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 48) (andR64Imm8Effect (π.pc code 48) 6 0xf8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (andR64Imm8Effect (π.pc code 48) 6 0xf8) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 49) (subR64R64Effect (π.pc code 49) 6 1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1] []) (.reg (.gpr 6))) #v[59, 1]
    (.letOp (n := 62) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (subR64R64Effect (π.pc code 49) 6 1) (Reg.operands [.gpr 6, .gpr 1] [])) #v[59, 1]
    (.letOp (n := 63) (.out (π.pc code 50) (addR64R64Effect (π.pc code 50) 7 8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 8] []) (.reg (.gpr 7))) #v[7, 8]
    (.letOp (n := 64) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (addR64R64Effect (π.pc code 50) 7 8) (Reg.operands [.gpr 7, .gpr 8] [])) #v[7, 8]
    (.letOp (n := 65) (.out (π.pc code 51) (addR64Imm8Effect (π.pc code 51) 7 0x8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (addR64Imm8Effect (π.pc code 51) 7 0x8) (Reg.operands [.gpr 7] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 52) (xorR32R32Effect (π.pc code 52) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (xorR32R32Effect (π.pc code 52) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 53) (movR64Imm64Effect (π.pc code 53) 9 0x8080808080808080) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR64Imm64Effect (π.pc code 53) 9 0x8080808080808080) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (fun _ => nopEffect (π.pc code 54) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 61), (7, 65), (8, 67), (9, 69), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64M64Effect (π.pc code 37) 8 (.base 14 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 14] []) (.reg (.gpr 8))) #v[14]
    (.letOp (n := 56) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.base 14 .none) s ((π.pc code 37) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 37) 8 (.base 14 .none)) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 57) (.out (π.pc code 38) (leaR64Effect (π.pc code 38) 1 (.sib 8 (some 7) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 8, .gpr 7] []) (.reg (.gpr 1))) #v[55, 7]
    (.letOp (n := 58) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (leaR64Effect (π.pc code 38) 1 (.sib 8 (some 7) 0 .none)) (Reg.operands [.gpr 8, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 59) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.base 14 (.d8 0x10)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 39) 6 (.base 14 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 14] [])) #v[6, 14]
    (.letOp (n := 60) (.out (π.pc code 40) (xorR32R32Effect (π.pc code 40) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (xorR32R32Effect (π.pc code 40) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 41) (movR64R64Effect (π.pc code 41) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 63) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64R64Effect (π.pc code 41) 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 64) (.out (π.pc code 42) (subR64Imm8Effect (π.pc code 42) 6 0xf) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[62]
    (.letOp (n := 65) (.out (π.pc code 42) (subR64Imm8Effect (π.pc code 42) 6 0xf) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (subR64Imm8Effect (π.pc code 42) 6 0xf) (Reg.operands [.gpr 6] [])) #v[62]
    (.letOp (n := 67) (.out (π.pc code 43) (atFlags (condHolds 3) (cmovR64R64Effect (π.pc code 43) 4 2 6)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 2))) #v[60, 64, 65]
    (.letOp (n := 68) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (atFlags (condHolds 3) (cmovR64R64Effect (π.pc code 43) 4 2 6)) (Reg.operands [.gpr 2, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[60, 64, 65]
    (.letOp (n := 69) (.out (π.pc code 44) (testR64R64Effect (π.pc code 44) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 70) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (testR64R64Effect (π.pc code 44) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 71) (.pure (condOp 4)) #v[69]
    (.terminate (.condBr (Fin.last 71) ⟨.local 57, RegMap.args [(0, 0), (1, 57), (2, 67), (3, 3), (4, 4), (6, 64), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 57), (2, 67), (3, 3), (4, 4), (6, 64), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 69), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (cmpR64R64Effect (π.pc code 35) 6 2) (EffectPart.reads (.flag .CF) [.gpr 6, .gpr 2] []) (.flag .CF)) #v[6, 2]
    (.letOp (n := 56) (.out (π.pc code 35) (cmpR64R64Effect (π.pc code 35) 6 2) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 2] []) (.flag .ZF)) #v[6, 2]
    (.letOp (n := 57) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (cmpR64R64Effect (π.pc code 35) 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 59, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movR64R64Effect (π.pc code 32) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR64R64Effect (π.pc code 32) 6 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 33) (addR64R64Effect (π.pc code 33) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[55, 0]
    (.letOp (n := 58) (.out (π.pc code 33) (addR64R64Effect (π.pc code 33) 6 0) (EffectPart.reads (.flag .CF) [.gpr 6, .gpr 0] []) (.flag .CF)) #v[55, 0]
    (.letOp (n := 59) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (addR64R64Effect (π.pc code 33) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 60) (.pure (condOp 2)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 59, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 26) (ForAllInputs (DataStorePre (π.pc code 26) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 26) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 26) 1 (.base 3 .none)) (Reg.operands [.gpr 1, .gpr 3] [])) #v[1, 3]
    (.letOp (n := 56) (.out (π.pc code 27) (addR64Imm8Effect (π.pc code 27) 4 0x20) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (addR64Imm8Effect (π.pc code 27) 4 0x20) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 28) (popR64Effect (π.pc code 28) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 28) (popR64Effect (π.pc code 28) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 28) (ForAllInputs (DataPopPre (π.pc code 28))) (popR64Effect (π.pc code 28) 1 3) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 29) (ForAllInputs (DataPopPre (π.pc code 29))) (popR64Effect (π.pc code 29) 2 14) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[62]
    (.letOp (n := 65) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 30) (ForAllInputs (DataPopPre (π.pc code 30))) (popR64Effect (π.pc code 30) 1 5) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 67) (.out (π.pc code 31) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[65]
    (.letOp (n := 68) (.out (π.pc code 31) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 31) (ForAllInputs (DataRetPre (π.pc code 31))) (retEffect) (Reg.operands [.gpr 4] [])) #v[65]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 58), (4, 68), (5, 64), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70) (some ⟨67, by decide⟩)))))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (xorR32R32Effect (π.pc code 25) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (xorR32R32Effect (π.pc code 25) 2 1 1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 24) (ForAllInputs (DataStorePre (π.pc code 24) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 24) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 24) 3 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 22) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 22) (.base 3 (.d8 0x8)) 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR64M64Effect (π.pc code 15) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 15) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 15) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 16) (movR64M64Effect (π.pc code 16) 2 (.base 14 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 14] []) (.reg (.gpr 2))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 16) (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.base 14 (.d8 0x8)) s ((π.pc code 16) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 16) 2 (.base 14 (.d8 0x8))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 17) (movR64M64Effect (π.pc code 17) 7 (.base 14 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 14] []) (.reg (.gpr 7))) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 14 (.d8 0x10)) s ((π.pc code 17) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 17) 7 (.base 14 (.d8 0x10))) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 61) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 1 2) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 19) (subR64R64Effect (π.pc code 19) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 7] []) (.reg (.gpr 1))) #v[61, 59]
    (.letOp (n := 64) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (subR64R64Effect (π.pc code 19) 1 7) (Reg.operands [.gpr 1, .gpr 7] [])) #v[61, 59]
    (.letOp (n := 65) (.out (π.pc code 20) (cmpR64R64Effect (π.pc code 20) 0 1) (EffectPart.reads (.flag .CF) [.gpr 0, .gpr 1] []) (.flag .CF)) #v[55, 63]
    (.letOp (n := 66) (.out (π.pc code 20) (cmpR64R64Effect (π.pc code 20) 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[55, 63]
    (.letOp (n := 67) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (cmpR64R64Effect (π.pc code 20) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[55, 63]
    (.letOp (n := 68) (.pure (condOp 6)) #v[65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 9, RegMap.args [(0, 55), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 5, RegMap.args [(0, 55), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 65), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR8Imm8Effect (π.pc code 12) 2 0 0x3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR8Imm8Effect (π.pc code 12) 2 0 0x3) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 13) (cmpM8Imm8Effect (π.pc code 13) 5 (.sib 4 none 0 (.d8 0x10)) 0x3) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 13) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 13) 5 (.sib 4 none 0 (.d8 0x10)) 0x3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 6, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movzxR32M8Effect (π.pc code 10) 5 0 (.sib 4 none 0 (.d8 0x9))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x9)) s ((π.pc code 10) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 10) 5 0 (.sib 4 none 0 (.d8 0x9))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (cmpM8Imm8Effect (π.pc code 8) 5 (.sib 4 none 0 (.d8 0x8)) 0x1) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 8) + BitVec.ofNat 64 5)) 1)) (cmpM8Imm8Effect (π.pc code 8) 5 (.sib 4 none 0 (.d8 0x8)) 0x1) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 3, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[57, 3]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 61) (.out (π.pc code 3) (subR64Imm8Effect (π.pc code 3) 4 0x20) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (subR64Imm8Effect (π.pc code 3) 4 0x20) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64R64Effect (π.pc code 5) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64R64Effect (π.pc code 5) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 67) (.out (π.pc code 6) (leaR64Effect (π.pc code 6) 7 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[61]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (leaR64Effect (π.pc code 6) 7 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 69) (.out (π.pc code 7) (callEffect (fun _ => (π.sym "f_405e70")) (π.pc code 8)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (callEffect (fun _ => (π.sym "f_405e70")) (π.pc code 8)) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 71) (.const ⟨64, π.pc code 8⟩) #v[]
    (.terminate (.call ⟨.fn "f_405e70", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 65), (4, 69), (5, 5), (6, 6), (7, 67), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 63), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node (b31 π) .nil .nil)
    (.node (b47 π) .nil .nil)) (.node (b23 π) (.node (b39 π) .nil .nil) (.node
    (b55 π) .nil .nil))) (.node (b11 π) (.node (b19 π) (.node (b35 π) .nil .nil) (.node
    (b51 π) .nil .nil)) (.node (b27 π) (.node (b43 π) .nil .nil) (.node (b59 π) .nil .nil))))
    (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node (b33 π) .nil .nil) (.node
    (b49 π) .nil .nil)) (.node (b25 π) (.node (b41 π) .nil .nil) (.node (b57 π) .nil .nil)))
    (.node (b13 π) (.node (b21 π) (.node (b37 π) .nil .nil) (.node (b53 π) .nil .nil)) (.node
    (b29 π) (.node (b45 π) .nil .nil) .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node
    (b16 π) (.node (b32 π) .nil .nil) (.node (b48 π) .nil .nil)) (.node (b24 π) (.node
    (b40 π) .nil .nil) (.node (b56 π) .nil .nil))) (.node (b12 π) (.node (b20 π) (.node
    (b36 π) .nil .nil) (.node (b52 π) .nil .nil)) (.node (b28 π) (.node (b44 π) .nil .nil) (.node
    (b60 π) .nil .nil)))) (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node (b34 π) .nil .nil)
    (.node (b50 π) .nil .nil)) (.node (b26 π) (.node (b42 π) .nil .nil) (.node
    (b58 π) .nil .nil))) (.node (b14 π) (.node (b22 π) (.node (b38 π) .nil .nil) (.node
    (b54 π) .nil .nil)) (.node (b30 π) (.node (b46 π) .nil .nil) .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_406060", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x406060 : Nat := 0
noncomputable abbrev block_0x406078 : Nat := 1
noncomputable abbrev block_0x40607f : Nat := 2
noncomputable abbrev block_0x406086 : Nat := 3
noncomputable abbrev block_0x40608f : Nat := 4
noncomputable abbrev block_0x4060a7 : Nat := 5
noncomputable abbrev block_0x4060ad : Nat := 6
noncomputable abbrev block_0x4060b0 : Nat := 7
noncomputable abbrev block_0x4060b2 : Nat := 8
noncomputable abbrev block_0x4060be : Nat := 9
noncomputable abbrev block_0x4060ca : Nat := 10
noncomputable abbrev block_0x4060d3 : Nat := 11
noncomputable abbrev block_0x4060f4 : Nat := 12
noncomputable abbrev block_0x406120 : Nat := 13
noncomputable abbrev block_0x40612a : Nat := 14
noncomputable abbrev block_0x40613a : Nat := 15
noncomputable abbrev block_0x406140 : Nat := 16
noncomputable abbrev block_0x406144 : Nat := 17
noncomputable abbrev block_0x406149 : Nat := 18
noncomputable abbrev block_0x406157 : Nat := 19
noncomputable abbrev block_0x406160 : Nat := 20
noncomputable abbrev block_0x40616b : Nat := 21
noncomputable abbrev block_0x406173 : Nat := 22
noncomputable abbrev block_0x406180 : Nat := 23
noncomputable abbrev block_0x40618e : Nat := 24
noncomputable abbrev block_0x406194 : Nat := 25
noncomputable abbrev block_0x40619e : Nat := 26
noncomputable abbrev block_0x4061a6 : Nat := 27
noncomputable abbrev block_0x4061b3 : Nat := 28
noncomputable abbrev block_0x4061c1 : Nat := 29
noncomputable abbrev block_0x4061ca : Nat := 30
noncomputable abbrev block_0x4061d0 : Nat := 31
noncomputable abbrev block_0x4061d5 : Nat := 32
noncomputable abbrev block_0x4061e2 : Nat := 33
noncomputable abbrev block_0x4061f0 : Nat := 34
noncomputable abbrev block_0x4061f9 : Nat := 35
noncomputable abbrev block_0x4061ff : Nat := 36
noncomputable abbrev block_0x406204 : Nat := 37
noncomputable abbrev block_0x40620e : Nat := 38
noncomputable abbrev block_0x406213 : Nat := 39
noncomputable abbrev block_0x40621d : Nat := 40
noncomputable abbrev block_0x40621f : Nat := 41
noncomputable abbrev block_0x406229 : Nat := 42
noncomputable abbrev block_0x406233 : Nat := 43
noncomputable abbrev block_0x406239 : Nat := 44
noncomputable abbrev block_0x40623d : Nat := 45
noncomputable abbrev block_0x406242 : Nat := 46
noncomputable abbrev block_0x406249 : Nat := 47
noncomputable abbrev block_0x40624b : Nat := 48
noncomputable abbrev block_0x406255 : Nat := 49
noncomputable abbrev block_0x40625b : Nat := 50
noncomputable abbrev block_0x406264 : Nat := 51
noncomputable abbrev block_0x40626b : Nat := 52
noncomputable abbrev block_0x406274 : Nat := 53
noncomputable abbrev block_0x40627b : Nat := 54
noncomputable abbrev block_0x406280 : Nat := 55
noncomputable abbrev block_0x406283 : Nat := 56
noncomputable abbrev block_0x40628c : Nat := 57
noncomputable abbrev block_0x406295 : Nat := 58
noncomputable abbrev block_0x40629e : Nat := 59
noncomputable abbrev block_0x4062a3 : Nat := 60

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 61 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 61 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_406060
