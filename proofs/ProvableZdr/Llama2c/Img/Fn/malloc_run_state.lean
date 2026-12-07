/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cwd
import X86Proofs.Lift.Generated.Footprints.Idiv
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.malloc_run_state

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x49, 0x89, 0xF4, 0x55, 0x53, 0x48, 0x89, 0xFB,
    0x48, 0x83, 0xEC, 0x48, 0x48, 0x63, 0x2E, 0x8B, 0x46, 0x10, 0x8B, 0x4E, 0x0C, 0xBE, 0x04, 0x00,
    0x00, 0x00, 0x0F, 0xAF, 0xC5, 0x48, 0x89, 0xEF, 0x89, 0x0C, 0x24, 0x99, 0xF7, 0xF9, 0x89, 0x44,
    0x24, 0x0C, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xEF, 0xBE, 0x04, 0x00, 0x00, 0x00, 0x48,
    0x89, 0x03, 0x48, 0x89, 0x44, 0x24, 0x38, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xEF, 0xBE,
    0x04, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x08, 0x48, 0x89, 0x44, 0x24, 0x30, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x4D, 0x63, 0x6C, 0x24, 0x04, 0xBE, 0x04, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x10,
    0x4C, 0x89, 0xEF, 0x48, 0x89, 0x44, 0x24, 0x28, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xEF,
    0xBE, 0x04, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x18, 0x48, 0x89, 0x44, 0x24, 0x20, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x89, 0xEF, 0xBE, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x20, 0x49,
    0x89, 0xC7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xEF, 0xBE, 0x04, 0x00, 0x00, 0x00, 0x49,
    0x89, 0xC6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x73, 0x28, 0x4C, 0x89, 0xEF, 0xBE, 0x01,
    0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x30, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xEF, 0xBE,
    0x04, 0x00, 0x00, 0x00, 0x49, 0x89, 0xC6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x73, 0x38,
    0x48, 0x89, 0xEF, 0xBE, 0x04, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x40, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x63, 0x6C, 0x24, 0x0C, 0xBE, 0x04, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x48, 0x48,
    0x89, 0xEF, 0x48, 0x89, 0x44, 0x24, 0x18, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xEF, 0xBE,
    0x04, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x50, 0x48, 0x89, 0x44, 0x24, 0x10, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x41, 0x8B, 0x6C, 0x24, 0x18, 0x8B, 0x0C, 0x24, 0xBE, 0x04, 0x00, 0x00, 0x00, 0x48,
    0x89, 0x43, 0x58, 0x49, 0x89, 0xC6, 0x0F, 0xAF, 0xCD, 0x48, 0x63, 0xF9, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x49, 0x63, 0x7C, 0x24, 0x14, 0xBE, 0x04, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x60, 0x49,
    0x89, 0xC5, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0F, 0xAF, 0x6C, 0x24, 0x08, 0xBE, 0x04, 0x00,
    0x00, 0x00, 0x48, 0x89, 0x04, 0x24, 0x48, 0x89, 0x43, 0x68, 0x8B, 0x44, 0x24, 0x0C, 0x0F, 0xAF,
    0xE8, 0x48, 0x63, 0xED, 0x48, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBE, 0x04, 0x00, 0x00,
    0x00, 0x48, 0x89, 0xEF, 0x48, 0x89, 0x43, 0x70, 0x49, 0x89, 0xC4, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x4C, 0x8B, 0x4C, 0x24, 0x30, 0x4C, 0x8B, 0x44, 0x24, 0x38, 0x48, 0x8B, 0x4C, 0x24, 0x28, 0x48,
    0x89, 0x43, 0x78, 0x48, 0x89, 0xC6, 0x4D, 0x85, 0xC9, 0x48, 0x8B, 0x54, 0x24, 0x20, 0x4C, 0x8B,
    0x5C, 0x24, 0x18, 0x0F, 0x94, 0xC0, 0x4D, 0x85, 0xC0, 0x4C, 0x8B, 0x54, 0x24, 0x10, 0x40, 0x0F,
    0x94, 0xC7, 0x09, 0xF8, 0x48, 0x85, 0xC9, 0x0F, 0x94, 0xC1, 0x09, 0xC8, 0x48, 0x85, 0xD2, 0x0F,
    0x94, 0xC2, 0x09, 0xD0, 0x4D, 0x85, 0xFF, 0x0F, 0x94, 0xC2, 0x09, 0xD0, 0x4D, 0x85, 0xDB, 0x0F,
    0x94, 0xC2, 0x09, 0xD0, 0x4D, 0x85, 0xD2, 0x0F, 0x94, 0xC2, 0x09, 0xD0, 0x4D, 0x85, 0xF6, 0x0F,
    0x94, 0xC2, 0x09, 0xD0, 0x4D, 0x85, 0xED, 0x0F, 0x94, 0xC2, 0x09, 0xD0, 0x48, 0x83, 0x3C, 0x24,
    0x00, 0x0F, 0x94, 0xC2, 0x09, 0xD0, 0x4D, 0x85, 0xE4, 0x0F, 0x94, 0xC2, 0x08, 0xD0, 0x75, 0x14,
    0x48, 0x85, 0xF6, 0x74, 0x0F, 0x48, 0x83, 0xC4, 0x48, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41,
    0x5E, 0x41, 0x5F, 0xC3, 0xBF, 0x00, 0x30, 0x41, 0x00, 0xBA, 0x0F, 0x00, 0x00, 0x00, 0xBE, 0x01,
    0x00, 0x00, 0x00, 0x48, 0x8B, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBF,
    0x01, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 2), (0x6, 2), (0x8, 3), (0xb, 1), (0xc, 1), (0xd, 3),
    (0x10, 4), (0x14, 3), (0x17, 3), (0x1a, 3), (0x1d, 5), (0x22, 3), (0x25, 3), (0x28, 3),
    (0x2b, 1), (0x2c, 2), (0x2e, 4), (0x32, 5), (0x37, 3), (0x3a, 5), (0x3f, 3), (0x42, 5),
    (0x47, 5), (0x4c, 3), (0x4f, 5), (0x54, 4), (0x58, 5), (0x5d, 5), (0x62, 5), (0x67, 5),
    (0x6c, 4), (0x70, 3), (0x73, 5), (0x78, 5), (0x7d, 3), (0x80, 5), (0x85, 4), (0x89, 5),
    (0x8e, 5), (0x93, 3), (0x96, 5), (0x9b, 4), (0x9f, 3), (0xa2, 5), (0xa7, 3), (0xaa, 5),
    (0xaf, 3), (0xb2, 5), (0xb7, 4), (0xbb, 3), (0xbe, 5), (0xc3, 4), (0xc7, 5), (0xcc, 3),
    (0xcf, 5), (0xd4, 3), (0xd7, 5), (0xdc, 4), (0xe0, 3), (0xe3, 5), (0xe8, 4), (0xec, 5),
    (0xf1, 5), (0xf6, 5), (0xfb, 4), (0xff, 3), (0x102, 5), (0x107, 5), (0x10c, 3), (0x10f, 5),
    (0x114, 4), (0x118, 5), (0x11d, 5), (0x122, 5), (0x127, 3), (0x12a, 5), (0x12f, 4), (0x133, 3),
    (0x136, 3), (0x139, 3), (0x13c, 5), (0x141, 5), (0x146, 5), (0x14b, 4), (0x14f, 3), (0x152, 5),
    (0x157, 6), (0x15d, 5), (0x162, 4), (0x166, 4), (0x16a, 4), (0x16e, 3), (0x171, 3), (0x174, 3),
    (0x177, 5), (0x17c, 5), (0x181, 3), (0x184, 4), (0x188, 3), (0x18b, 5), (0x190, 5), (0x195, 5),
    (0x19a, 5), (0x19f, 4), (0x1a3, 3), (0x1a6, 3), (0x1a9, 5), (0x1ae, 5), (0x1b3, 3), (0x1b6, 3),
    (0x1b9, 5), (0x1be, 4), (0x1c2, 2), (0x1c4, 3), (0x1c7, 3), (0x1ca, 2), (0x1cc, 3), (0x1cf, 3),
    (0x1d2, 2), (0x1d4, 3), (0x1d7, 3), (0x1da, 2), (0x1dc, 3), (0x1df, 3), (0x1e2, 2), (0x1e4, 3),
    (0x1e7, 3), (0x1ea, 2), (0x1ec, 3), (0x1ef, 3), (0x1f2, 2), (0x1f4, 3), (0x1f7, 3), (0x1fa, 2),
    (0x1fc, 5), (0x201, 3), (0x204, 2), (0x206, 3), (0x209, 3), (0x20c, 2), (0x20e, 2), (0x210, 3),
    (0x213, 2), (0x215, 4), (0x219, 1), (0x21a, 1), (0x21b, 2), (0x21d, 2), (0x21f, 2), (0x221, 2),
    (0x223, 1), (0x224, 5), (0x229, 5), (0x22e, 5), (0x233, 7), (0x23a, 5), (0x23f, 5), (0x244, 5),
    (0x249, 7)]
  relocs := [⟨0x33, .plt32, "calloc", (-4)⟩, ⟨0x48, .plt32, "calloc", (-4)⟩,
    ⟨0x5e, .plt32, "calloc", (-4)⟩, ⟨0x79, .plt32, "calloc", (-4)⟩, ⟨0x8f, .plt32, "calloc", (-4)⟩,
    ⟨0xa3, .plt32, "calloc", (-4)⟩, ⟨0xb3, .plt32, "calloc", (-4)⟩, ⟨0xc8, .plt32, "calloc", (-4)⟩,
    ⟨0xd8, .plt32, "calloc", (-4)⟩, ⟨0xed, .plt32, "calloc", (-4)⟩, ⟨0x108, .plt32, "calloc", (-4)⟩,
    ⟨0x11e, .plt32, "calloc", (-4)⟩, ⟨0x13d, .plt32, "calloc", (-4)⟩,
    ⟨0x153, .plt32, "calloc", (-4)⟩, ⟨0x178, .plt32, "calloc", (-4)⟩,
    ⟨0x18c, .plt32, "calloc", (-4)⟩, ⟨0x236, .pc32, "stderr", (-4)⟩,
    ⟨0x23b, .plt32, "fwrite", (-4)⟩, ⟨0x245, .plt32, "exit", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xd (.node 0x28 (.node 0x67 (.node 0xec
    (.node 0x1e4 .nil .nil) .nil) (.node 0x174 (.node 0x244 .nil .nil) .nil)) (.node 0xaa
    (.node 0x133 (.node 0x210 .nil .nil) .nil) (.node 0x1b6 .nil .nil))) (.node 0x42 (.node 0x89
    (.node 0x10f (.node 0x1fa .nil .nil) .nil) (.node 0x195 .nil .nil)) (.node 0xcc (.node 0x152
    (.node 0x221 .nil .nil) .nil) (.node 0x1cf .nil .nil)))) (.node 0x1a (.node 0x32 (.node 0x78
    (.node 0xff (.node 0x1ef .nil .nil) .nil) (.node 0x184 .nil .nil)) (.node 0xbb (.node 0x141
    (.node 0x21a .nil .nil) .nil) (.node 0x1c4 .nil .nil))) (.node 0x54 (.node 0x9b (.node 0x122
    (.node 0x206 .nil .nil) .nil) (.node 0x1a6 .nil .nil)) (.node 0xdc (.node 0x166
    (.node 0x22e .nil .nil) .nil) (.node 0x1da .nil .nil))))) (.node 0xb (.node 0x14 (.node 0x2c
    (.node 0x70 (.node 0xf6 (.node 0x1ea .nil .nil) .nil) (.node 0x17c .nil .nil)) (.node 0xb2
    (.node 0x139 (.node 0x215 .nil .nil) .nil) (.node 0x1be .nil .nil))) (.node 0x4c (.node 0x93
    (.node 0x118 (.node 0x201 .nil .nil) .nil) (.node 0x19f .nil .nil)) (.node 0xd4 (.node 0x15d
    (.node 0x224 .nil .nil) .nil) (.node 0x1d4 .nil .nil)))) (.node 0x22 (.node 0x3a (.node 0x80
    (.node 0x107 (.node 0x1f4 .nil .nil) .nil) (.node 0x18b .nil .nil)) (.node 0xc3 (.node 0x14b
    (.node 0x21d .nil .nil) .nil) (.node 0x1ca .nil .nil))) (.node 0x5d (.node 0xa2 (.node 0x12a
    (.node 0x20c .nil .nil) .nil) (.node 0x1ae .nil .nil)) (.node 0xe3 (.node 0x16e
    (.node 0x23a .nil .nil) .nil) (.node 0x1df .nil .nil)))))) (.node 0x4 (.node 0x8 (.node 0x10
    (.node 0x2b (.node 0x6c (.node 0xf1 (.node 0x1e7 .nil .nil) .nil) (.node 0x177
    (.node 0x249 .nil .nil) .nil)) (.node 0xaf (.node 0x136 (.node 0x213 .nil .nil) .nil)
    (.node 0x1b9 .nil .nil))) (.node 0x47 (.node 0x8e (.node 0x114 (.node 0x1fc .nil .nil) .nil)
    (.node 0x19a .nil .nil)) (.node 0xcf (.node 0x157 (.node 0x223 .nil .nil) .nil)
    (.node 0x1d2 .nil .nil)))) (.node 0x1d (.node 0x37 (.node 0x7d (.node 0x102
    (.node 0x1f2 .nil .nil) .nil) (.node 0x188 .nil .nil)) (.node 0xbe (.node 0x146
    (.node 0x21b .nil .nil) .nil) (.node 0x1c7 .nil .nil))) (.node 0x58 (.node 0x9f (.node 0x127
    (.node 0x209 .nil .nil) .nil) (.node 0x1a9 .nil .nil)) (.node 0xe0 (.node 0x16a
    (.node 0x233 .nil .nil) .nil) (.node 0x1dc .nil .nil))))) (.node 0xc (.node 0x17 (.node 0x2e
    (.node 0x73 (.node 0xfb (.node 0x1ec .nil .nil) .nil) (.node 0x181 .nil .nil)) (.node 0xb7
    (.node 0x13c (.node 0x219 .nil .nil) .nil) (.node 0x1c2 .nil .nil))) (.node 0x4f (.node 0x96
    (.node 0x11d (.node 0x204 .nil .nil) .nil) (.node 0x1a3 .nil .nil)) (.node 0xd7 (.node 0x162
    (.node 0x229 .nil .nil) .nil) (.node 0x1d7 .nil .nil)))) (.node 0x25 (.node 0x3f (.node 0x85
    (.node 0x10c (.node 0x1f7 .nil .nil) .nil) (.node 0x190 .nil .nil)) (.node 0xc7 (.node 0x14f
    (.node 0x21f .nil .nil) .nil) (.node 0x1cc .nil .nil))) (.node 0x62 (.node 0xa7 (.node 0x12f
    (.node 0x20e .nil .nil) .nil) (.node 0x1b3 .nil .nil)) (.node 0xe8 (.node 0x171
    (.node 0x23f .nil .nil) .nil) (.node 0x1e2 .nil .nil)))))))
  firsts := (.node 0x0 (.node 0xa (.node 0x19 (.node 0x2e (.node 0x58 .nil .nil)
    (.node 0x9e .nil .nil)) (.node 0x40 (.node 0x82 .nil .nil) .nil)) (.node 0x24 (.node 0x37
    (.node 0x66 .nil .nil) .nil) (.node 0x4b (.node 0x91 .nil .nil) .nil))) (.node 0x14
    (.node 0x1e (.node 0x32 (.node 0x61 .nil .nil) (.node 0xa0 .nil .nil)) (.node 0x46
    (.node 0x8f .nil .nil) .nil)) (.node 0x29 (.node 0x3b (.node 0x74 .nil .nil) .nil) (.node 0x53
    (.node 0x99 .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [2, 2, 2, 2, 2, 1, 2, 3, 1, 3]
    (.node [2, 2, 1, 1, 3] (.node [2, 2, 2, 3] (.node [2, 2, 1, 1, 2, 2, 2, 2, 3] .nil .nil)
    (.node [2, 3] .nil .nil)) (.node [2, 2, 1, 2, 1, 3]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1] .nil .nil) .nil)) (.node [2, 2, 1, 1, 3]
    (.node [2, 2, 2, 3] (.node [2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] .nil .nil) .nil)
    (.node [2, 2, 2, 1, 2, 2, 2, 3] (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil) .nil)))
    (.node [2, 2, 1, 1, 3] (.node [2, 2, 1, 2, 1, 3] (.node [1, 2, 2, 1, 3]
    (.node [2, 2, 1, 2, 3] .nil .nil) (.node [1] .nil .nil)) (.node [2, 2, 1, 1, 3]
    (.node [2, 1] .nil .nil) .nil)) (.node [2, 2, 1, 2, 3] (.node [1, 2, 2, 1, 3]
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] .nil .nil) .nil) (.node [2, 2, 1, 2, 3]
    (.node [2, 2, 2, 2, 3] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fff8 (.node 0x6dff81ffc0ff78 (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0bf3f
    (.node 0x6dff81ffc0ff3f .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc0ff1f
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0bf3f
    (.node 0x6dff81ffc0f0b9 .nil .nil) .nil) (.node 0x6dff81ffc0bf1d
    (.node 0x6dff81ffc00fd7 .nil .nil) .nil))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0df3f
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ef3f .nil .nil) (.node 0x0 .nil .nil))
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ffc07f3f
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81ffc8ffff .nil .nil) .nil) (.node 0x6dff81ffc0df3f
    (.node 0x6dff81ffc0ff39 .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 160)

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 158) (movR32Imm32Effect (π.pc code 158) 5 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 158) (fun s => s.RIP = (π.pc code 158)) (movR32Imm32Effect (π.pc code 158) 5 7 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 159) (callEffect (fun _ => (π.sym "exit")) (π.pc code 160)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 159) (ForAllInputs (DataPushPre (π.pc code 159))) (callEffect (fun _ => (π.sym "exit")) (π.pc code 160)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 160⟩) #v[]
    (.terminate (.call ⟨.fn "exit", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 24, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 153) (movR32Imm32Effect (π.pc code 153) 5 7 0x413000) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 153) (fun s => s.RIP = (π.pc code 153)) (movR32Imm32Effect (π.pc code 153) 5 7 0x413000) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 154) (movR32Imm32Effect (π.pc code 154) 5 2 0xf) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 154) (fun s => s.RIP = (π.pc code 154)) (movR32Imm32Effect (π.pc code 154) 5 2 0xf) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 155) (movR32Imm32Effect (π.pc code 155) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 155) (fun s => s.RIP = (π.pc code 155)) (movR32Imm32Effect (π.pc code 155) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 156) (movR64M64Effect (π.pc code 156) 1 (.rip (π.rel32 code 16))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 156) (ForAllInputs (DataLoadPre (π.pc code 156) (fun s => AddrMode.addr (.rip (π.rel32 code 16)) s ((π.pc code 156) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 156) 1 (.rip (π.rel32 code 16))) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 157) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 158)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 157) (ForAllInputs (DataPushPre (π.pc code 157))) (callEffect (fun _ => (π.sym "fwrite")) (π.pc code 158)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 158⟩) #v[]
    (.terminate (.call ⟨.fn "fwrite", RegMap.args [(0, 0), (1, 61), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 23, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 145) (addR64Imm8Effect (π.pc code 145) 4 0x48) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 145) (fun s => s.RIP = (π.pc code 145)) (addR64Imm8Effect (π.pc code 145) 4 0x48) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 146) (popR64Effect (π.pc code 146) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 146) (popR64Effect (π.pc code 146) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 146) (ForAllInputs (DataPopPre (π.pc code 146))) (popR64Effect (π.pc code 146) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 147) (popR64Effect (π.pc code 147) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 147) (popR64Effect (π.pc code 147) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 147) (ForAllInputs (DataPopPre (π.pc code 147))) (popR64Effect (π.pc code 147) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 148) (popR64Effect (π.pc code 148) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 148) (popR64Effect (π.pc code 148) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 148) (ForAllInputs (DataPopPre (π.pc code 148))) (popR64Effect (π.pc code 148) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 149) (popR64Effect (π.pc code 149) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 149) (popR64Effect (π.pc code 149) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 149) (ForAllInputs (DataPopPre (π.pc code 149))) (popR64Effect (π.pc code 149) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 150) (popR64Effect (π.pc code 150) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 150) (popR64Effect (π.pc code 150) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 150) (ForAllInputs (DataPopPre (π.pc code 150))) (popR64Effect (π.pc code 150) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 151) (popR64Effect (π.pc code 151) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 151) (popR64Effect (π.pc code 151) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 151) (ForAllInputs (DataPopPre (π.pc code 151))) (popR64Effect (π.pc code 151) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 152) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 152) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 152) (ForAllInputs (DataRetPre (π.pc code 152))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 143) (testR64R64Effect (π.pc code 143) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 56) (.exec (π.pc code 143) (fun s => s.RIP = (π.pc code 143)) (testR64R64Effect (π.pc code 143) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 130) (testR64R64Effect (π.pc code 130) 14 14) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 14] []) (.flag .ZF)) #v[14, 14]
    (.letOp (n := 56) (.exec (π.pc code 130) (fun s => s.RIP = (π.pc code 130)) (testR64R64Effect (π.pc code 130) 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 57) (.out (π.pc code 131) (atFlags (condHolds 4) (setccR8Effect (π.pc code 131) 3 2)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[2, 55]
    (.letOp (n := 58) (.exec (π.pc code 131) (fun s => s.RIP = (π.pc code 131)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 131) 3 2)) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[2, 55]
    (.letOp (n := 59) (.out (π.pc code 132) (orR32R32Effect (π.pc code 132) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 57]
    (.letOp (n := 60) (.exec (π.pc code 132) (fun s => s.RIP = (π.pc code 132)) (orR32R32Effect (π.pc code 132) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 57]
    (.letOp (n := 61) (.out (π.pc code 133) (testR64R64Effect (π.pc code 133) 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 62) (.exec (π.pc code 133) (fun s => s.RIP = (π.pc code 133)) (testR64R64Effect (π.pc code 133) 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 63) (.out (π.pc code 134) (atFlags (condHolds 4) (setccR8Effect (π.pc code 134) 3 2)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 134) (fun s => s.RIP = (π.pc code 134)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 134) 3 2)) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 135) (orR32R32Effect (π.pc code 135) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[59, 63]
    (.letOp (n := 66) (.exec (π.pc code 135) (fun s => s.RIP = (π.pc code 135)) (orR32R32Effect (π.pc code 135) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[59, 63]
    (.letOp (n := 67) (.out (π.pc code 136) (cmpMImm8Effect (π.pc code 136) 5 64 (.sib 4 none 0 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 136) (ForAllInputs (DataLoadPre (π.pc code 136) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 136) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 136) 5 64 (.sib 4 none 0 .none) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.out (π.pc code 137) (atFlags (condHolds 4) (setccR8Effect (π.pc code 137) 3 2)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[63, 67]
    (.letOp (n := 70) (.exec (π.pc code 137) (fun s => s.RIP = (π.pc code 137)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 137) 3 2)) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[63, 67]
    (.letOp (n := 71) (.out (π.pc code 138) (orR32R32Effect (π.pc code 138) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[65, 69]
    (.letOp (n := 72) (.exec (π.pc code 138) (fun s => s.RIP = (π.pc code 138)) (orR32R32Effect (π.pc code 138) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[65, 69]
    (.letOp (n := 73) (.out (π.pc code 139) (testR64R64Effect (π.pc code 139) 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 74) (.exec (π.pc code 139) (fun s => s.RIP = (π.pc code 139)) (testR64R64Effect (π.pc code 139) 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 75) (.out (π.pc code 140) (atFlags (condHolds 4) (setccR8Effect (π.pc code 140) 3 2)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[69, 73]
    (.letOp (n := 76) (.exec (π.pc code 140) (fun s => s.RIP = (π.pc code 140)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 140) 3 2)) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[69, 73]
    (.letOp (n := 77) (.out (π.pc code 141) (orR8R8Effect (π.pc code 141) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[71, 75]
    (.letOp (n := 78) (.out (π.pc code 141) (orR8R8Effect (π.pc code 141) 2 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[71, 75]
    (.letOp (n := 79) (.exec (π.pc code 141) (fun s => s.RIP = (π.pc code 141)) (orR8R8Effect (π.pc code 141) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[71, 75]
    (.letOp (n := 80) (.pure (condOp 5)) #v[78]
    (.terminate (.condBr (Fin.last 80) ⟨.local 22, RegMap.args [(0, 77), (1, 1), (2, 75), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩ ⟨.local 20, RegMap.args [(0, 77), (1, 1), (2, 75), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 78), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (atFlags (condHolds 4) (setccR8Effect (π.pc code 116) 3 1)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 1))) #v[1, 19]
    (.letOp (n := 56) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 116) 3 1)) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[1, 19]
    (.letOp (n := 57) (.out (π.pc code 117) (orR32R32Effect (π.pc code 117) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[0, 55]
    (.letOp (n := 58) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (orR32R32Effect (π.pc code 117) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 55]
    (.letOp (n := 59) (.out (π.pc code 118) (testR64R64Effect (π.pc code 118) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 60) (.exec (π.pc code 118) (fun s => s.RIP = (π.pc code 118)) (testR64R64Effect (π.pc code 118) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 61) (.out (π.pc code 119) (atFlags (condHolds 4) (setccR8Effect (π.pc code 119) 3 2)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[2, 59]
    (.letOp (n := 62) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 119) 3 2)) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[2, 59]
    (.letOp (n := 63) (.out (π.pc code 120) (orR32R32Effect (π.pc code 120) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 120) (fun s => s.RIP = (π.pc code 120)) (orR32R32Effect (π.pc code 120) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 121) (testR64R64Effect (π.pc code 121) 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 66) (.exec (π.pc code 121) (fun s => s.RIP = (π.pc code 121)) (testR64R64Effect (π.pc code 121) 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.letOp (n := 67) (.out (π.pc code 122) (atFlags (condHolds 4) (setccR8Effect (π.pc code 122) 3 2)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[61, 65]
    (.letOp (n := 68) (.exec (π.pc code 122) (fun s => s.RIP = (π.pc code 122)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 122) 3 2)) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[61, 65]
    (.letOp (n := 69) (.out (π.pc code 123) (orR32R32Effect (π.pc code 123) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[63, 67]
    (.letOp (n := 70) (.exec (π.pc code 123) (fun s => s.RIP = (π.pc code 123)) (orR32R32Effect (π.pc code 123) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[63, 67]
    (.letOp (n := 71) (.out (π.pc code 124) (testR64R64Effect (π.pc code 124) 11 11) (EffectPart.reads (.flag .ZF) [.gpr 11, .gpr 11] []) (.flag .ZF)) #v[11, 11]
    (.letOp (n := 72) (.exec (π.pc code 124) (fun s => s.RIP = (π.pc code 124)) (testR64R64Effect (π.pc code 124) 11 11) (Reg.operands [.gpr 11, .gpr 11] [])) #v[11, 11]
    (.letOp (n := 73) (.out (π.pc code 125) (atFlags (condHolds 4) (setccR8Effect (π.pc code 125) 3 2)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[67, 71]
    (.letOp (n := 74) (.exec (π.pc code 125) (fun s => s.RIP = (π.pc code 125)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 125) 3 2)) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[67, 71]
    (.letOp (n := 75) (.out (π.pc code 126) (orR32R32Effect (π.pc code 126) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[69, 73]
    (.letOp (n := 76) (.exec (π.pc code 126) (fun s => s.RIP = (π.pc code 126)) (orR32R32Effect (π.pc code 126) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[69, 73]
    (.letOp (n := 77) (.out (π.pc code 127) (testR64R64Effect (π.pc code 127) 10 10) (EffectPart.reads (.flag .ZF) [.gpr 10, .gpr 10] []) (.flag .ZF)) #v[10, 10]
    (.letOp (n := 78) (.exec (π.pc code 127) (fun s => s.RIP = (π.pc code 127)) (testR64R64Effect (π.pc code 127) 10 10) (Reg.operands [.gpr 10, .gpr 10] [])) #v[10, 10]
    (.letOp (n := 79) (.out (π.pc code 128) (atFlags (condHolds 4) (setccR8Effect (π.pc code 128) 3 2)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[73, 77]
    (.letOp (n := 80) (.exec (π.pc code 128) (fun s => s.RIP = (π.pc code 128)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 128) 3 2)) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[73, 77]
    (.letOp (n := 81) (.out (π.pc code 129) (orR32R32Effect (π.pc code 129) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[75, 79]
    (.letOp (n := 82) (.exec (π.pc code 129) (fun s => s.RIP = (π.pc code 129)) (orR32R32Effect (π.pc code 129) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[75, 79]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 81), (1, 55), (2, 79), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 83⟩)))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR64M64Effect (π.pc code 102) 9 (.sib 4 none 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 4] []) (.reg (.gpr 9))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 102) (ForAllInputs (DataLoadPre (π.pc code 102) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 102) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 102) 9 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 103) (movR64M64Effect (π.pc code 103) 8 (.sib 4 none 0 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 4] []) (.reg (.gpr 8))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 103) (ForAllInputs (DataLoadPre (π.pc code 103) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 103) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 103) 8 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 104) (movR64M64Effect (π.pc code 104) 1 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 104) (ForAllInputs (DataLoadPre (π.pc code 104) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 104) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 104) 1 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 105) (ForAllInputs (DataStorePre (π.pc code 105) (fun s => AddrMode.addr (.base 3 (.d8 0x78)) s ((π.pc code 105) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 105) 0 (.base 3 (.d8 0x78))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 62) (.out (π.pc code 106) (movR64R64Effect (π.pc code 106) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 63) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (movR64R64Effect (π.pc code 106) 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 64) (.out (π.pc code 107) (testR64R64Effect (π.pc code 107) 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 65) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (testR64R64Effect (π.pc code 107) 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[55, 55]
    (.letOp (n := 66) (.out (π.pc code 108) (movR64M64Effect (π.pc code 108) 2 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 108) (ForAllInputs (DataLoadPre (π.pc code 108) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 108) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 108) 2 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.out (π.pc code 109) (movR64M64Effect (π.pc code 109) 11 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 11)) [.gpr 4] []) (.reg (.gpr 11))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 109) (ForAllInputs (DataLoadPre (π.pc code 109) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 109) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 109) 11 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.out (π.pc code 110) (atFlags (condHolds 4) (setccR8Effect (π.pc code 110) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[0, 64]
    (.letOp (n := 71) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 110) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[0, 64]
    (.letOp (n := 72) (.out (π.pc code 111) (testR64R64Effect (π.pc code 111) 8 8) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 8] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 73) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (testR64R64Effect (π.pc code 111) 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[57, 57]
    (.letOp (n := 74) (.out (π.pc code 112) (movR64M64Effect (π.pc code 112) 10 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 10)) [.gpr 4] []) (.reg (.gpr 10))) #v[4]
    (.letOp (n := 75) (.exec (π.pc code 112) (ForAllInputs (DataLoadPre (π.pc code 112) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 112) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 112) 10 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 76) (.out (π.pc code 113) (atFlags (condHolds 4) (setccR8Effect (π.pc code 113) 4 7)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 7))) #v[7, 72]
    (.letOp (n := 77) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 113) 4 7)) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[7, 72]
    (.letOp (n := 78) (.out (π.pc code 114) (orR32R32Effect (π.pc code 114) 2 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[70, 76]
    (.letOp (n := 79) (.exec (π.pc code 114) (fun s => s.RIP = (π.pc code 114)) (orR32R32Effect (π.pc code 114) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[70, 76]
    (.letOp (n := 80) (.out (π.pc code 115) (testR64R64Effect (π.pc code 115) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 81) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (testR64R64Effect (π.pc code 115) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[59, 59]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 78), (1, 59), (2, 66), (3, 3), (4, 4), (5, 5), (6, 62), (7, 76), (8, 57), (9, 55), (10, 74), (11, 68), (12, 12), (13, 13), (14, 14), (15, 15), (19, 80), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 82⟩))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 97) (movR32Imm32Effect (π.pc code 97) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (movR32Imm32Effect (π.pc code 97) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 98) (movR64R64Effect (π.pc code 98) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (movR64R64Effect (π.pc code 98) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.base 3 (.d8 0x70)) s ((π.pc code 99) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 99) 0 (.base 3 (.d8 0x70))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 60) (.out (π.pc code 100) (movR64R64Effect (π.pc code 100) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movR64R64Effect (π.pc code 100) 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.out (π.pc code 101) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 102)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 101) (ForAllInputs (DataPushPre (π.pc code 101))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 102)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 102⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 60), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (imulR32M32Effect (π.pc code 88) 6 5 (.sib 12 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 12] []) (.reg (.gpr 5))) #v[5, 12]
    (.letOp (n := 56) (.exec (π.pc code 88) (ForAllInputs (DataLoadPre (π.pc code 88) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x8)) s ((π.pc code 88) + BitVec.ofNat 64 6)) 4)) (imulR32M32Effect (π.pc code 88) 6 5 (.sib 12 none 0 (.d8 0x8))) (Reg.operands [.gpr 5, .gpr 12] [])) #v[5, 12]
    (.letOp (n := 57) (.out (π.pc code 89) (movR32Imm32Effect (π.pc code 89) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (movR32Imm32Effect (π.pc code 89) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 90) (ForAllInputs (DataStorePre (π.pc code 90) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 90) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 90) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 60) (.exec (π.pc code 91) (ForAllInputs (DataStorePre (π.pc code 91) (fun s => AddrMode.addr (.base 3 (.d8 0x68)) s ((π.pc code 91) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 91) 0 (.base 3 (.d8 0x68))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 61) (.out (π.pc code 92) (movR32M32LowEffect (π.pc code 92) 0 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 92) (ForAllInputs (DataLoadPre (π.pc code 92) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 92) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 92) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 93) (imulR32R32Effect (π.pc code 93) 3 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[55, 61]
    (.letOp (n := 64) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (imulR32R32Effect (π.pc code 93) 3 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[55, 61]
    (.letOp (n := 65) (.out (π.pc code 94) (movsxdR64R32Effect (π.pc code 94) 3 5 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movsxdR64R32Effect (π.pc code 94) 3 5 5) (Reg.operands [.gpr 5] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 95) (movR64R64Effect (π.pc code 95) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (movR64R64Effect (π.pc code 95) 7 5) (Reg.operands [.gpr 5] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 96) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 97)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 70) (.exec (π.pc code 96) (ForAllInputs (DataPushPre (π.pc code 96))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 97)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 71) (.const ⟨64, π.pc code 97⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 69), (5, 65), (6, 57), (7, 67), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ { target := .local 16, kept := #v[], arity := rfl, guard := some (Fin.last 71) }))))))))))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (movsxdR64M32Effect (π.pc code 83) 5 7 (.sib 12 none 0 (.d8 0x14))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 83) (ForAllInputs (DataLoadPre (π.pc code 83) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x14)) s ((π.pc code 83) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 83) 5 7 (.sib 12 none 0 (.d8 0x14))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 84) (movR32Imm32Effect (π.pc code 84) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR32Imm32Effect (π.pc code 84) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 85) (ForAllInputs (DataStorePre (π.pc code 85) (fun s => AddrMode.addr (.base 3 (.d8 0x60)) s ((π.pc code 85) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 85) 0 (.base 3 (.d8 0x60))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 60) (.out (π.pc code 86) (movR64R64Effect (π.pc code 86) 13 0) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (movR64R64Effect (π.pc code 86) 13 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.out (π.pc code 87) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 88)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 87) (ForAllInputs (DataPushPre (π.pc code 87))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 88)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 88⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 60), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 15, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (movR32M32Effect (π.pc code 75) 5 (.sib 12 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 12] []) (.reg (.gpr 5))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x18)) s ((π.pc code 75) + BitVec.ofNat 64 5)) 4)) (movR32M32Effect (π.pc code 75) 5 (.sib 12 none 0 (.d8 0x18))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 76) (movR32M32LowEffect (π.pc code 76) 1 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 76) (ForAllInputs (DataLoadPre (π.pc code 76) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 76) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 76) 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 77) (movR32Imm32Effect (π.pc code 77) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movR32Imm32Effect (π.pc code 77) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 78) (ForAllInputs (DataStorePre (π.pc code 78) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((π.pc code 78) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 78) 0 (.base 3 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 62) (.out (π.pc code 79) (movR64R64Effect (π.pc code 79) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0] []) (.reg (.gpr 14))) #v[0]
    (.letOp (n := 63) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movR64R64Effect (π.pc code 79) 14 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 64) (.out (π.pc code 80) (imulR32R32Effect (π.pc code 80) 3 1 5) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 5] []) (.reg (.gpr 1))) #v[57, 55]
    (.letOp (n := 65) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (imulR32R32Effect (π.pc code 80) 3 1 5) (Reg.operands [.gpr 1, .gpr 5] [])) #v[57, 55]
    (.letOp (n := 66) (.out (π.pc code 81) (movsxdR64R32Effect (π.pc code 81) 3 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[64]
    (.letOp (n := 67) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movsxdR64R32Effect (π.pc code 81) 3 7 1) (Reg.operands [.gpr 1] [])) #v[64]
    (.letOp (n := 68) (.out (π.pc code 82) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 83)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 82) (ForAllInputs (DataPushPre (π.pc code 82))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 83)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.const ⟨64, π.pc code 83⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 64), (2, 2), (3, 3), (4, 68), (5, 55), (6, 59), (7, 66), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 62), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 14, kept := #v[], arity := rfl, guard := some (Fin.last 70) })))))))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (movR64R64Effect (π.pc code 70) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (movR64R64Effect (π.pc code 70) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 71) (movR32Imm32Effect (π.pc code 71) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (movR32Imm32Effect (π.pc code 71) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 72) (ForAllInputs (DataStorePre (π.pc code 72) (fun s => AddrMode.addr (.base 3 (.d8 0x50)) s ((π.pc code 72) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 72) 0 (.base 3 (.d8 0x50))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 60) (.exec (π.pc code 73) (ForAllInputs (DataStorePre (π.pc code 73) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 73) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 73) 0 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 61) (.out (π.pc code 74) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 75)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 74) (ForAllInputs (DataPushPre (π.pc code 74))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 75)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 75⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (movsxdR64M32Effect (π.pc code 64) 5 5 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 64) (ForAllInputs (DataLoadPre (π.pc code 64) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 64) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 64) 5 5 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 65) (movR32Imm32Effect (π.pc code 65) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (movR32Imm32Effect (π.pc code 65) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 66) (ForAllInputs (DataStorePre (π.pc code 66) (fun s => AddrMode.addr (.base 3 (.d8 0x48)) s ((π.pc code 66) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 66) 0 (.base 3 (.d8 0x48))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 60) (.out (π.pc code 67) (movR64R64Effect (π.pc code 67) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (movR64R64Effect (π.pc code 67) 7 5) (Reg.operands [.gpr 5] [])) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 68) (ForAllInputs (DataStorePre (π.pc code 68) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 68) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 68) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 63) (.out (π.pc code 69) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 70)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 69) (ForAllInputs (DataPushPre (π.pc code 69))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 70)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 70⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 55), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 59) (ForAllInputs (DataStorePre (π.pc code 59) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 59) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 59) 14 (.base 3 (.d8 0x38))) (Reg.operands [.gpr 14, .gpr 3] [])) #v[14, 3]
    (.letOp (n := 56) (.out (π.pc code 60) (movR64R64Effect (π.pc code 60) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 57) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (movR64R64Effect (π.pc code 60) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 58) (.out (π.pc code 61) (movR32Imm32Effect (π.pc code 61) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (movR32Imm32Effect (π.pc code 61) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 62) (ForAllInputs (DataStorePre (π.pc code 62) (fun s => AddrMode.addr (.base 3 (.d8 0x40)) s ((π.pc code 62) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 62) 0 (.base 3 (.d8 0x40))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 61) (.out (π.pc code 63) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 64)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 63) (ForAllInputs (DataPushPre (π.pc code 63))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 64)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 64⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movR64R64Effect (π.pc code 55) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR64R64Effect (π.pc code 55) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 56) (movR32Imm32Effect (π.pc code 56) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movR32Imm32Effect (π.pc code 56) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 57) (movR64R64Effect (π.pc code 57) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0] []) (.reg (.gpr 14))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movR64R64Effect (π.pc code 57) 14 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 58) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 59)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 58) (ForAllInputs (DataPushPre (π.pc code 58))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 59)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 59⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 50) (ForAllInputs (DataStorePre (π.pc code 50) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 50) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 50) 14 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 14, .gpr 3] [])) #v[14, 3]
    (.letOp (n := 56) (.out (π.pc code 51) (movR64R64Effect (π.pc code 51) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 57) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (movR64R64Effect (π.pc code 51) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 58) (.out (π.pc code 52) (movR32Imm32Effect (π.pc code 52) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR32Imm32Effect (π.pc code 52) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 53) (ForAllInputs (DataStorePre (π.pc code 53) (fun s => AddrMode.addr (.base 3 (.d8 0x30)) s ((π.pc code 53) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 53) 0 (.base 3 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 61) (.out (π.pc code 54) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 55)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 54) (ForAllInputs (DataPushPre (π.pc code 54))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 55)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 55⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 58), (7, 56), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 9, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (movR64R64Effect (π.pc code 46) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (movR64R64Effect (π.pc code 46) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 47) (movR32Imm32Effect (π.pc code 47) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR32Imm32Effect (π.pc code 47) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 48) (movR64R64Effect (π.pc code 48) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0] []) (.reg (.gpr 14))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR64R64Effect (π.pc code 48) 14 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 49) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 50)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 49) (ForAllInputs (DataPushPre (π.pc code 49))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 50)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 50⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 59), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (movR64R64Effect (π.pc code 41) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR64R64Effect (π.pc code 41) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 42) (movR32Imm32Effect (π.pc code 42) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR32Imm32Effect (π.pc code 42) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 43) (ForAllInputs (DataStorePre (π.pc code 43) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 43) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 43) 0 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 60) (.out (π.pc code 44) (movR64R64Effect (π.pc code 44) 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR64R64Effect (π.pc code 44) 15 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.out (π.pc code 45) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 46)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 45) (ForAllInputs (DataPushPre (π.pc code 45))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 46)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.const ⟨64, π.pc code 46⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (movR64R64Effect (π.pc code 36) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movR64R64Effect (π.pc code 36) 7 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 37) (movR32Imm32Effect (π.pc code 37) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (movR32Imm32Effect (π.pc code 37) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s ((π.pc code 38) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 38) 0 (.base 3 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 60) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 39) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 39) 0 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 61) (.out (π.pc code 40) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 41)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 40) (ForAllInputs (DataPushPre (π.pc code 40))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 41)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 41⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movsxdR64M32Effect (π.pc code 30) 5 13 (.sib 12 none 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 12] []) (.reg (.gpr 13))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.sib 12 none 0 (.d8 0x4)) s ((π.pc code 30) + BitVec.ofNat 64 5)) 4)) (movsxdR64M32Effect (π.pc code 30) 5 13 (.sib 12 none 0 (.d8 0x4))) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 31) (movR32Imm32Effect (π.pc code 31) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR32Imm32Effect (π.pc code 31) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 32) (ForAllInputs (DataStorePre (π.pc code 32) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 32) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 32) 0 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 60) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 7 13) (EffectPart.reads (.reg (.gpr 7)) [.gpr 13] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 7 13) (Reg.operands [.gpr 13] [])) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 34) (ForAllInputs (DataStorePre (π.pc code 34) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 34) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 34) 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 63) (.out (π.pc code 35) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 36)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 35) (ForAllInputs (DataPushPre (π.pc code 35))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 36)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 36⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 57), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 55), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR64R64Effect (π.pc code 25) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR64R64Effect (π.pc code 25) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 26) (movR32Imm32Effect (π.pc code 26) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (movR32Imm32Effect (π.pc code 26) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 27) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 27) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 60) (.exec (π.pc code 28) (ForAllInputs (DataStorePre (π.pc code 28) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x30)) s ((π.pc code 28) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 28) 0 (.sib 4 none 0 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 61) (.out (π.pc code 29) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 30)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 29) (ForAllInputs (DataPushPre (π.pc code 29))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 30)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 30⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64R64Effect (π.pc code 20) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR64R64Effect (π.pc code 20) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 21) (movR32Imm32Effect (π.pc code 21) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32Imm32Effect (π.pc code 21) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 22) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 22) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 60) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 23) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 23) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 61) (.out (π.pc code 24) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 25)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 24) (ForAllInputs (DataPushPre (π.pc code 24))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 25)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 25⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR32M32LowEffect (π.pc code 10) 0 (.base 6 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 10) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 10) 0 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 11) (movR32M32LowEffect (π.pc code 11) 1 (.base 6 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.base 6 (.d8 0xc)) s ((π.pc code 11) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 11) 1 (.base 6 (.d8 0xc))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 12) (movR32Imm32Effect (π.pc code 12) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32Imm32Effect (π.pc code 12) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 13) (imulR32R32Effect (π.pc code 13) 3 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 5] []) (.reg (.gpr 0))) #v[55, 5]
    (.letOp (n := 62) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (imulR32R32Effect (π.pc code 13) 3 0 5) (Reg.operands [.gpr 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 63) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 64) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 65) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 15) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 15) 1 (.sib 4 none 0 .none)) (Reg.operands [.gpr 1, .gpr 4] [])) #v[57, 4]
    (.letOp (n := 66) (.out (π.pc code 16) (cdqEffect (π.pc code 16) 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[61]
    (.letOp (n := 67) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (cdqEffect (π.pc code 16) 1) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 68) (.out (π.pc code 17) (idivR32Effect (π.pc code 17) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1, .gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[57, 66, 61]
    (.letOp (n := 69) (.out (π.pc code 17) (idivR32Effect (π.pc code 17) 2 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[57, 66, 61]
    (.letOp (n := 70) (.exec (π.pc code 17) (DivPre (fun s => s.RIP = (π.pc code 17)) (fun s => IdivDefined ((Operand.reg 2 : Operand 32).read s ++ (Operand.reg 0 : Operand 32).read s) ((Operand.reg 1 : Operand 32).read s))) (idivR32Effect (π.pc code 17) 2 1) (Reg.operands [.gpr 1, .gpr 2, .gpr 0] [])) #v[57, 66, 61]
    (.letOp (n := 71) (.exec (π.pc code 18) (ForAllInputs (DataStorePre (π.pc code 18) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 18) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 18) 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[69, 4]
    (.letOp (n := 72) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 73) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "calloc")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 74) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "calloc", RegMap.args [(0, 69), (1, 57), (2, 68), (3, 3), (4, 72), (5, 5), (6, 59), (7, 63), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 74) })))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[57, 13]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[57, 13]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[59, 12]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[59, 12]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[61, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[61, 5]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 71) (.out (π.pc code 8) (subR64Imm8Effect (π.pc code 8) 4 0x48) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (subR64Imm8Effect (π.pc code 8) 4 0x48) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 73) (.out (π.pc code 9) (movsxdR64M32Effect (π.pc code 9) 3 5 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 6] []) (.reg (.gpr 5))) #v[6]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 9) + BitVec.ofNat 64 3)) 4)) (movsxdR64M32Effect (π.pc code 9) 3 5 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 1, RegMap.args [(3, 69), (4, 71), (5, 73), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) (.node
    (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) .nil .nil) .nil) (.node (b13 π) (.node (b21 π) .nil .nil) .nil))) (.node
    (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) (.node (b24 π) .nil .nil)) (.node
    (b12 π) (.node (b20 π) .nil .nil) .nil)) (.node (b6 π) (.node (b10 π) (.node
    (b18 π) .nil .nil) .nil) (.node (b14 π) (.node (b22 π) .nil .nil) .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"malloc_run_state", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x401570 : Nat := 0
noncomputable abbrev block_0x401587 : Nat := 1
noncomputable abbrev block_0x4015a7 : Nat := 2
noncomputable abbrev block_0x4015bc : Nat := 3
noncomputable abbrev block_0x4015d2 : Nat := 4
noncomputable abbrev block_0x4015ed : Nat := 5
noncomputable abbrev block_0x401603 : Nat := 6
noncomputable abbrev block_0x401617 : Nat := 7
noncomputable abbrev block_0x401627 : Nat := 8
noncomputable abbrev block_0x40163c : Nat := 9
noncomputable abbrev block_0x40164c : Nat := 10
noncomputable abbrev block_0x401661 : Nat := 11
noncomputable abbrev block_0x40167c : Nat := 12
noncomputable abbrev block_0x401692 : Nat := 13
noncomputable abbrev block_0x4016b1 : Nat := 14
noncomputable abbrev block_0x4016c7 : Nat := 15
noncomputable abbrev block_0x4016ec : Nat := 16
noncomputable abbrev block_0x401700 : Nat := 17
noncomputable abbrev block_0x401737 : Nat := 18
noncomputable abbrev block_0x40175c : Nat := 19
noncomputable abbrev block_0x401780 : Nat := 20
noncomputable abbrev block_0x401785 : Nat := 21
noncomputable abbrev block_0x401794 : Nat := 22
noncomputable abbrev block_0x4017af : Nat := 23
noncomputable abbrev block_0x4017b9 : Nat := 24

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 25 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 25 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.malloc_run_state
