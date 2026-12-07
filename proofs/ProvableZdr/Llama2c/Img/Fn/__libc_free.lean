/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cmpxchg
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__libc_free

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x85, 0xFF, 0x0F, 0x84, 0x70, 0x01, 0x00, 0x00, 0x41, 0x55, 0x49, 0x89, 0xF9, 0x41, 0x54,
    0x55, 0x53, 0x48, 0x83, 0xEC, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0F, 0xB6, 0x71, 0xFD,
    0x48, 0x89, 0xC3, 0x89, 0xF1, 0x89, 0xF5, 0x83, 0xE1, 0x1F, 0x83, 0xE5, 0x1F, 0xF6, 0x40, 0x20,
    0x1F, 0x75, 0x1A, 0x48, 0x81, 0x78, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x76, 0x10, 0x48, 0x8B, 0x40,
    0x20, 0x48, 0x25, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0x83, 0xE8, 0x10, 0xEB, 0x1B, 0x0F, 0xB7, 0x43,
    0x20, 0x48, 0x8D, 0x15, 0x00, 0x00, 0x00, 0x00, 0x66, 0xC1, 0xE8, 0x06, 0x83, 0xE0, 0x3F, 0x0F,
    0xB7, 0x04, 0x42, 0xC1, 0xE0, 0x04, 0x48, 0x98, 0x0F, 0xB6, 0xD1, 0x48, 0x0F, 0xAF, 0xD0, 0x48,
    0x03, 0x43, 0x10, 0x48, 0x8D, 0x54, 0x10, 0x0C, 0x89, 0xF0, 0xC0, 0xE8, 0x05, 0x40, 0x80, 0xFE,
    0x9F, 0x77, 0x7D, 0x0F, 0xB6, 0xC0, 0x48, 0x89, 0xD6, 0x4C, 0x29, 0xCE, 0x48, 0x39, 0xC6, 0x73,
    0x01, 0xF4, 0x48, 0x89, 0xD6, 0x48, 0x29, 0xC6, 0x80, 0x3E, 0x00, 0x74, 0x01, 0xF4, 0x80, 0x3A,
    0x00, 0x74, 0x01, 0xF4, 0xBE, 0x01, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xBF, 0x02, 0x00, 0x00, 0x00,
    0xD3, 0xE6, 0x0F, 0xB6, 0x4B, 0x20, 0x41, 0xC6, 0x41, 0xFD, 0xFF, 0x66, 0x41, 0x89, 0x41, 0xFE,
    0xD3, 0xE7, 0x83, 0xEF, 0x01, 0x8B, 0x53, 0x1C, 0x8B, 0x43, 0x18, 0x09, 0xD0, 0x85, 0xC6, 0x74,
    0x01, 0xF4, 0x85, 0xD2, 0x74, 0x4E, 0x01, 0xF0, 0x39, 0xF8, 0x74, 0x48, 0x0F, 0xB6, 0x05, 0x00,
    0x00, 0x00, 0x00, 0x8D, 0x0C, 0x16, 0x84, 0xC0, 0x74, 0x35, 0x89, 0xD0, 0xF0, 0x0F, 0xB1, 0x4B,
    0x1C, 0x39, 0xC2, 0x75, 0xD0, 0x48, 0x83, 0xC4, 0x08, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0xC3,
    0x3C, 0x05, 0x74, 0x01, 0xF4, 0x8B, 0x42, 0xFC, 0x48, 0x83, 0xF8, 0x04, 0x77, 0x01, 0xF4, 0x80,
    0x7A, 0xFB, 0x00, 0x0F, 0x84, 0x6D, 0xFF, 0xFF, 0xFF, 0xF4, 0xE9, 0x67, 0xFF, 0xFF, 0xFF, 0x89,
    0x4B, 0x1C, 0xEB, 0xD1, 0x0F, 0xB6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x25, 0x00, 0x00,
    0x00, 0x00, 0x84, 0xC0, 0x75, 0x39, 0x48, 0x89, 0xDF, 0x89, 0xEE, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x4C, 0x89, 0xE7, 0x48, 0x89, 0xD3, 0x48, 0x89, 0xC5, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85,
    0xDB, 0x74, 0xA2, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xDE, 0x48, 0x89, 0xEF, 0x44, 0x8B,
    0x28, 0x49, 0x89, 0xC4, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x45, 0x89, 0x2C, 0x24, 0xEB, 0x86, 0x4C,
    0x89, 0xE7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xBD, 0xC3]
  instrs := [(0x0, 3), (0x3, 6), (0x9, 2), (0xb, 3), (0xe, 2), (0x10, 1), (0x11, 1), (0x12, 4),
    (0x16, 5), (0x1b, 5), (0x20, 3), (0x23, 2), (0x25, 2), (0x27, 3), (0x2a, 3), (0x2d, 4),
    (0x31, 2), (0x33, 8), (0x3b, 2), (0x3d, 4), (0x41, 6), (0x47, 4), (0x4b, 2), (0x4d, 4),
    (0x51, 7), (0x58, 4), (0x5c, 3), (0x5f, 4), (0x63, 3), (0x66, 2), (0x68, 3), (0x6b, 4),
    (0x6f, 4), (0x73, 5), (0x78, 2), (0x7a, 3), (0x7d, 4), (0x81, 2), (0x83, 3), (0x86, 3),
    (0x89, 3), (0x8c, 3), (0x8f, 2), (0x91, 1), (0x92, 3), (0x95, 3), (0x98, 3), (0x9b, 2),
    (0x9d, 1), (0x9e, 3), (0xa1, 2), (0xa3, 1), (0xa4, 5), (0xa9, 2), (0xab, 5), (0xb0, 2),
    (0xb2, 4), (0xb6, 5), (0xbb, 5), (0xc0, 2), (0xc2, 3), (0xc5, 3), (0xc8, 3), (0xcb, 2),
    (0xcd, 2), (0xcf, 2), (0xd1, 1), (0xd2, 2), (0xd4, 2), (0xd6, 2), (0xd8, 2), (0xda, 2),
    (0xdc, 7), (0xe3, 3), (0xe6, 2), (0xe8, 2), (0xea, 2), (0xec, 5), (0xf1, 2), (0xf3, 2),
    (0xf5, 4), (0xf9, 1), (0xfa, 1), (0xfb, 2), (0xfd, 2), (0xff, 1), (0x100, 2), (0x102, 2),
    (0x104, 1), (0x105, 3), (0x108, 4), (0x10c, 2), (0x10e, 1), (0x10f, 4), (0x113, 6), (0x119, 1),
    (0x11f, 3), (0x122, 2), (0x124, 7), (0x12b, 7), (0x132, 2), (0x134, 2), (0x136, 3), (0x139, 2),
    (0x13b, 5), (0x140, 3), (0x143, 3), (0x146, 3), (0x149, 5), (0x14e, 3), (0x151, 2), (0x153, 5),
    (0x158, 3), (0x15b, 3), (0x15e, 3), (0x161, 3), (0x164, 5), (0x169, 4), (0x16d, 2), (0x16f, 3),
    (0x172, 5), (0x177, 2), (0x179, 1)]
  relocs := [⟨0x17, .plt32, "get_meta", (-4)⟩, ⟨0x54, .pc32, "__malloc_size_classes", (-4)⟩,
    ⟨0xdf, .pc32, "__libc", (-1)⟩, ⟨0x127, .pc32, "__libc", (-1)⟩,
    ⟨0x12e, .pc32, "__malloc_lock", (-4)⟩, ⟨0x13c, .plt32, "nontrivial_free", (-4)⟩,
    ⟨0x14a, .plt32, "__unlock", (-4)⟩, ⟨0x154, .plt32, "__errno_location", (-4)⟩,
    ⟨0x165, .plt32, "__munmap", (-4)⟩, ⟨0x173, .plt32, "__lock", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0xb (.node 0x12 (.node 0x2d (.node 0x6b
    (.node 0xcb .nil .nil) (.node 0x119 .nil .nil)) (.node 0x9b (.node 0xf3 .nil .nil)
    (.node 0x153 .nil .nil))) (.node 0x4d (.node 0x86 (.node 0xda .nil .nil)
    (.node 0x139 .nil .nil)) (.node 0xb0 (.node 0x102 .nil .nil) (.node 0x16f .nil .nil))))
    (.node 0x23 (.node 0x3d (.node 0x7a (.node 0xd2 .nil .nil) (.node 0x12b .nil .nil))
    (.node 0xa3 (.node 0xfb .nil .nil) (.node 0x161 .nil .nil))) (.node 0x5f (.node 0x91
    (.node 0xe8 .nil .nil) (.node 0x146 .nil .nil)) (.node 0xc0 (.node 0x10c .nil .nil) .nil))))
    (.node 0x10 (.node 0x1b (.node 0x33 (.node 0x73 (.node 0xcf .nil .nil)
    (.node 0x122 .nil .nil)) (.node 0x9e (.node 0xf9 .nil .nil) (.node 0x15b .nil .nil)))
    (.node 0x58 (.node 0x8c (.node 0xe3 .nil .nil) (.node 0x140 .nil .nil)) (.node 0xb6
    (.node 0x105 .nil .nil) (.node 0x177 .nil .nil)))) (.node 0x27 (.node 0x47 (.node 0x81
    (.node 0xd6 .nil .nil) (.node 0x134 .nil .nil)) (.node 0xa9 (.node 0xff .nil .nil)
    (.node 0x169 .nil .nil))) (.node 0x66 (.node 0x95 (.node 0xec .nil .nil)
    (.node 0x14e .nil .nil)) (.node 0xc5 (.node 0x10f .nil .nil) .nil))))) (.node 0x9 (.node 0xe
    (.node 0x16 (.node 0x31 (.node 0x6f (.node 0xcd .nil .nil) (.node 0x11f .nil .nil))
    (.node 0x9d (.node 0xf5 .nil .nil) (.node 0x158 .nil .nil))) (.node 0x51 (.node 0x89
    (.node 0xdc .nil .nil) (.node 0x13b .nil .nil)) (.node 0xb2 (.node 0x104 .nil .nil)
    (.node 0x172 .nil .nil)))) (.node 0x25 (.node 0x41 (.node 0x7d (.node 0xd4 .nil .nil)
    (.node 0x132 .nil .nil)) (.node 0xa4 (.node 0xfd .nil .nil) (.node 0x164 .nil .nil)))
    (.node 0x63 (.node 0x92 (.node 0xea .nil .nil) (.node 0x149 .nil .nil)) (.node 0xc2
    (.node 0x10e .nil .nil) .nil)))) (.node 0x11 (.node 0x20 (.node 0x3b (.node 0x78
    (.node 0xd1 .nil .nil) (.node 0x124 .nil .nil)) (.node 0xa1 (.node 0xfa .nil .nil)
    (.node 0x15e .nil .nil))) (.node 0x5c (.node 0x8f (.node 0xe6 .nil .nil)
    (.node 0x143 .nil .nil)) (.node 0xbb (.node 0x108 .nil .nil) (.node 0x179 .nil .nil))))
    (.node 0x2a (.node 0x4b (.node 0x83 (.node 0xd8 .nil .nil) (.node 0x136 .nil .nil))
    (.node 0xab (.node 0x100 .nil .nil) (.node 0x16d .nil .nil))) (.node 0x68 (.node 0x98
    (.node 0xf1 .nil .nil) (.node 0x151 .nil .nil)) (.node 0xc8 (.node 0x113 .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0x2 (.node 0x11 (.node 0x26 (.node 0x3d (.node 0x69 .nil .nil) .nil)
    (.node 0x58 .nil .nil)) (.node 0x30 (.node 0x48 (.node 0x75 .nil .nil) .nil)
    (.node 0x5f .nil .nil))) (.node 0x17 (.node 0x2b (.node 0x43 (.node 0x6f .nil .nil) .nil)
    (.node 0x5c .nil .nil)) (.node 0x33 (.node 0x50 (.node 0x79 .nil .nil) .nil)
    (.node 0x62 .nil .nil)))) (.node 0x9 (.node 0x13 (.node 0x27 (.node 0x42
    (.node 0x6d .nil .nil) .nil) (.node 0x59 .nil .nil)) (.node 0x31 (.node 0x4c
    (.node 0x77 .nil .nil) .nil) (.node 0x60 .nil .nil))) (.node 0x1e (.node 0x2c (.node 0x45
    (.node 0x70 .nil .nil) .nil) (.node 0x5d .nil .nil)) (.node 0x34 (.node 0x56
    (.node 0x7a .nil .nil) .nil) (.node 0x66 .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 1] (.node [2, 2, 2, 2, 2, 2, 3] (.node [3, 1] (.node [2] (.node [2, 2, 2, 2, 1]
    (.node [2, 2, 2, 3] .nil .nil) .nil) (.node [0] .nil .nil)) (.node [0] (.node [2, 2, 2, 1]
    (.node [1, 0] .nil .nil) .nil) (.node [0] .nil .nil))) (.node [2, 2, 2, 2, 2, 2, 2] (.node [0]
    (.node [2, 1] (.node [3] .nil .nil) .nil) (.node [0] .nil .nil)) (.node [0]
    (.node [2, 3, 3, 3, 3, 3] (.node [0] .nil .nil) .nil) (.node [2, 2, 2, 1] .nil .nil))))
    (.node [2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 0] (.node [2, 2, 2, 1] (.node [0]
    (.node [2, 1] .nil .nil) .nil) (.node [2, 3, 1] .nil .nil)) (.node [2, 1] (.node [2, 2, 2, 1]
    (.node [2, 3] .nil .nil) .nil) (.node [1, 0] .nil .nil))) (.node [2, 2, 2, 2, 2, 2, 3, 1]
    (.node [2, 2, 2, 1] (.node [2, 2, 1] (.node [2, 2, 2, 2, 3] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 2, 2, 2, 2, 1, 1, 2, 2] (.node [2, 1]
    (.node [3] .nil .nil) .nil) (.node [2, 2, 3] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fdff (.node 0x6dff81ffc0ef7b (.node 0x6dff81ffc0ef3f
    (.node 0x6dff81ffc0effa (.node 0x6dff81ffc0ff57 .nil .nil) .nil) (.node 0x0 .nil .nil))
    (.node 0x0 (.node 0x6dff81ffc0effc (.node 0x6dff81ffc0ffd7 .nil .nil) .nil)
    (.node 0x0 .nil .nil))) (.node 0x6dff81ffc0ef7a (.node 0x0 (.node 0x6dff81ffc0efff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x0 .nil .nil)) (.node 0x0
    (.node 0x6dff81ffc0cfd7 (.node 0x6dff81ffc0fb3f .nil .nil) .nil)
    (.node 0x6dff81ffc0ef7e .nil .nil)))) (.node 0x6dff81ffc0ef11 (.node 0x6dff81ffc0ef7b
    (.node 0x6dff81ffc0ef3f (.node 0x0 (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc0ef3e .nil .nil)) (.node 0x6dff81ffc0ef3e (.node 0x6dff81ffc0effe
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc0cfdf .nil .nil)))
    (.node 0x6dff81ffc0ef7b (.node 0x6dff81ffc0ef3f (.node 0x6dff81ffc0efff
    (.node 0x6c00807fc0c33f .nil .nil) .nil) (.node 0x6dff81ffc0ef3f .nil .nil))
    (.node 0x6dff81ffc0ef3a (.node 0x6dff81ffc0ef3f (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc0fb3f .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 122) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 122) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 122) (ForAllInputs (DataRetPre (π.pc code 122))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b37 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 30, RegMap.args (entryMap (live 37)) 55⟩)

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 119) (movR64R64Effect (π.pc code 119) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 119) (fun s => s.RIP = (π.pc code 119)) (movR64R64Effect (π.pc code 119) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 120) (callEffect (fun _ => (π.sym "__lock")) (π.pc code 121)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 120) (ForAllInputs (DataPushPre (π.pc code 120))) (callEffect (fun _ => (π.sym "__lock")) (π.pc code 121)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 121⟩) #v[]
    (.terminate (.call ⟨.fn "__lock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 37, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 117) (ForAllInputs (DataStorePre (π.pc code 117) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 117) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 117) 13 (.sib 12 none 0 .none)) (Reg.operands [.gpr 13, .gpr 12] [])) #v[13, 12]
    (.terminate (.br ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 112) (movR64R64Effect (π.pc code 112) 6 3) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 112) (fun s => s.RIP = (π.pc code 112)) (movR64R64Effect (π.pc code 112) 6 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 113) (movR64R64Effect (π.pc code 113) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (movR64R64Effect (π.pc code 113) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 114) (movR32M32Effect (π.pc code 114) 13 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 13)) [.gpr 0] []) (.reg (.gpr 13))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 114) (ForAllInputs (DataLoadPre (π.pc code 114) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 114) + BitVec.ofNat 64 3)) 4)) (movR32M32Effect (π.pc code 114) 13 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 115) (movR64R64Effect (π.pc code 115) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (movR64R64Effect (π.pc code 115) 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.out (π.pc code 116) (callEffect (fun _ => (π.sym "__munmap")) (π.pc code 117)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 116) (ForAllInputs (DataPushPre (π.pc code 116))) (callEffect (fun _ => (π.sym "__munmap")) (π.pc code 117)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 117⟩) #v[]
    (.terminate (.call ⟨.fn "__munmap", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (12, 61), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 35, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 112)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 111) (ForAllInputs (DataPushPre (π.pc code 111))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 112)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 112⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 34, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 109) (testR64R64Effect (π.pc code 109) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (testR64R64Effect (π.pc code 109) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 33, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 105) (movR64R64Effect (π.pc code 105) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (movR64R64Effect (π.pc code 105) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 106) (movR64R64Effect (π.pc code 106) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (movR64R64Effect (π.pc code 106) 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 107) (movR64R64Effect (π.pc code 107) 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (movR64R64Effect (π.pc code 107) 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 108) (callEffect (fun _ => (π.sym "__unlock")) (π.pc code 109)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 108) (ForAllInputs (DataPushPre (π.pc code 108))) (callEffect (fun _ => (π.sym "__unlock")) (π.pc code 109)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 109⟩) #v[]
    (.terminate (.call ⟨.fn "__unlock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 61), (5, 59), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 32, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR64R64Effect (π.pc code 102) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (movR64R64Effect (π.pc code 102) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 103) (movR32R32Effect (π.pc code 103) 2 6 5) (EffectPart.reads (.reg (.gpr 6)) [.gpr 5] []) (.reg (.gpr 6))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movR32R32Effect (π.pc code 103) 2 6 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 104) (callEffect (fun _ => (π.sym "nontrivial_free")) (π.pc code 105)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 104) (ForAllInputs (DataPushPre (π.pc code 104))) (callEffect (fun _ => (π.sym "nontrivial_free")) (π.pc code 105)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 105⟩) #v[]
    (.terminate (.call ⟨.fn "nontrivial_free", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 31, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 98) (movzxR32M8Effect (π.pc code 98) 7 0 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 98) (ForAllInputs (DataLoadPre (π.pc code 98) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 98) + BitVec.ofNat 64 7)) 1)) (movzxR32M8Effect (π.pc code 98) 7 0 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 99) (leaR64Effect (π.pc code 99) 12 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (leaR64Effect (π.pc code 99) 12 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 100) (testR8R8Effect (π.pc code 100) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (testR8R8Effect (π.pc code 100) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 36, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 30, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 96) (ForAllInputs (DataStorePre (π.pc code 96) (fun s => AddrMode.addr (.base 3 (.d8 0x1c)) s ((π.pc code 96) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 96) 1 (.base 3 (.d8 0x1c))) (Reg.operands [.gpr 1, .gpr 3] [])) #v[1, 3]
    (.terminate (.br ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b27 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 27)) 55⟩ { target := .local 27, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (cmpM8Imm8Effect (π.pc code 93) 4 (.base 2 (.d8 0xfb)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 93) (ForAllInputs (DataLoadPre (π.pc code 93) (fun s => AddrMode.addr (.base 2 (.d8 0xfb)) s ((π.pc code 93) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 93) 4 (.base 2 (.d8 0xfb)) 0x0) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b25 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 25)) 55⟩ { target := .local 25, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (movR32M32LowEffect (π.pc code 89) 0 (.base 2 (.d8 0xfc))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 89) (ForAllInputs (DataLoadPre (π.pc code 89) (fun s => AddrMode.addr (.base 2 (.d8 0xfc)) s ((π.pc code 89) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 89) 0 (.base 2 (.d8 0xfc))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 90) (cmpR64Imm8Effect (π.pc code 90) 0 0x4) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 90) (cmpR64Imm8Effect (π.pc code 90) 0 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (cmpR64Imm8Effect (π.pc code 90) 0 0x4) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 7)) #v[57, 58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 26, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 25, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 57), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b23 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 23)) 55⟩ { target := .local 23, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 86) (cmpAlImm8Effect (π.pc code 86) 0x5) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (cmpAlImm8Effect (π.pc code 86) 0x5) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 80) (addR64Imm8Effect (π.pc code 80) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (addR64Imm8Effect (π.pc code 80) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 81) (popR64Effect (π.pc code 81) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 81) (popR64Effect (π.pc code 81) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 81) (ForAllInputs (DataPopPre (π.pc code 81))) (popR64Effect (π.pc code 81) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 82) (popR64Effect (π.pc code 82) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 82) (popR64Effect (π.pc code 82) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 82) (ForAllInputs (DataPopPre (π.pc code 82))) (popR64Effect (π.pc code 82) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 83) (popR64Effect (π.pc code 83) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 83) (popR64Effect (π.pc code 83) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 83) (ForAllInputs (DataPopPre (π.pc code 83))) (popR64Effect (π.pc code 83) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 84) (popR64Effect (π.pc code 84) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 84) (popR64Effect (π.pc code 84) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 84) (ForAllInputs (DataPopPre (π.pc code 84))) (popR64Effect (π.pc code 84) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 85) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[67]
    (.letOp (n := 70) (.out (π.pc code 85) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 85) (ForAllInputs (DataRetPre (π.pc code 85))) (retEffect) (Reg.operands [.gpr 4] [])) #v[67]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 70), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72) (some ⟨69, by decide⟩)))))))))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (movR32R32Effect (π.pc code 76) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movR32R32Effect (π.pc code 76) 2 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 77) (cmpxchgMRAtEffect (π.pc code 77) 5 32 1 (.base 3 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1, .gpr 0, .gpr 3] []) (.reg (.gpr 0))) #v[1, 55, 3]
    (.letOp (n := 58) (.exec (π.pc code 77) (ForAllInputs (DataLockedRmwPre (π.pc code 77) (fun s => AddrMode.addr (.base 3 (.d8 0x1c)) s ((π.pc code 77) + BitVec.ofNat 64 5)) 4)) (cmpxchgMRAtEffect (π.pc code 77) 5 32 1 (.base 3 (.d8 0x1c))) (Reg.operands [.gpr 1, .gpr 0, .gpr 3] [])) #v[1, 55, 3]
    (.letOp (n := 59) (.out (π.pc code 78) (cmpR32R32Effect (π.pc code 78) 2 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 57]
    (.letOp (n := 60) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (cmpR32R32Effect (π.pc code 78) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 15, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 21, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (movzxR32M8Effect (π.pc code 72) 7 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 72) (ForAllInputs (DataLoadPre (π.pc code 72) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 72) + BitVec.ofNat 64 7)) 1)) (movzxR32M8Effect (π.pc code 72) 7 0 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 73) (leaR32Effect (π.pc code 73) 3 1 (.sib 6 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6, .gpr 2] []) (.reg (.gpr 1))) #v[6, 2]
    (.letOp (n := 58) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (leaR32Effect (π.pc code 73) 3 1 (.sib 6 (some 2) 0 .none)) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 2]
    (.letOp (n := 59) (.out (π.pc code 74) (testR8R8Effect (π.pc code 74) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (testR8R8Effect (π.pc code 74) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 28, RegMap.args [(0, 55), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 20, RegMap.args [(0, 55), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (addR32R32Effect (π.pc code 69) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6] []) (.reg (.gpr 0))) #v[0, 6]
    (.letOp (n := 56) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (addR32R32Effect (π.pc code 69) 2 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[0, 6]
    (.letOp (n := 57) (.out (π.pc code 70) (cmpR32R32Effect (π.pc code 70) 2 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[55, 7]
    (.letOp (n := 58) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (cmpR32R32Effect (π.pc code 70) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 29, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 19, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (testR32R32Effect (π.pc code 67) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (testR32R32Effect (π.pc code 67) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b16 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 16)) 55⟩ { target := .local 16, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (movR32M32LowEffect (π.pc code 61) 2 (.base 3 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.base 3 (.d8 0x1c)) s ((π.pc code 61) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 61) 2 (.base 3 (.d8 0x1c))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 62) (movR32M32LowEffect (π.pc code 62) 0 (.base 3 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 62) (ForAllInputs (DataLoadPre (π.pc code 62) (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s ((π.pc code 62) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 62) 0 (.base 3 (.d8 0x18))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 63) (orR32R32Effect (π.pc code 63) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (orR32R32Effect (π.pc code 63) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 64) (testR32R32Effect (π.pc code 64) 2 6 0) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 0] []) (.flag .ZF)) #v[6, 59]
    (.letOp (n := 62) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (testR32R32Effect (π.pc code 64) 2 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 59]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 17, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 16, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (movR32Imm32Effect (π.pc code 52) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR32Imm32Effect (π.pc code 52) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 53) (xorR32R32Effect (π.pc code 53) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (xorR32R32Effect (π.pc code 53) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 54) (movR32Imm32Effect (π.pc code 54) 5 7 0x2) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR32Imm32Effect (π.pc code 54) 5 7 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 55) (shlR32ClEffect (π.pc code 55) 2 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[55, 1]
    (.letOp (n := 62) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (shlR32ClEffect (π.pc code 55) 2 6) (Reg.operands [.gpr 6, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 1]
    (.letOp (n := 63) (.out (π.pc code 56) (movzxR32M8Effect (π.pc code 56) 4 1 (.base 3 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 3] []) (.reg (.gpr 1))) #v[3]
    (.letOp (n := 64) (.exec (π.pc code 56) (ForAllInputs (DataLoadPre (π.pc code 56) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 56) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 56) 4 1 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 65) (.exec (π.pc code 57) (ForAllInputs (DataStorePre (π.pc code 57) (fun s => AddrMode.addr (.base 9 (.d8 0xfd)) s ((π.pc code 57) + BitVec.ofNat 64 5)) 1)) (movM8Imm8RexEffect (π.pc code 57) (.base 9 (.d8 0xfd)) 0xff) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 66) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.base 9 (.d8 0xfe)) s ((π.pc code 58) + BitVec.ofNat 64 5)) 2)) (movM16R16Effect (π.pc code 58) 5 0 (.base 9 (.d8 0xfe))) (Reg.operands [.gpr 0, .gpr 9] [])) #v[57, 9]
    (.letOp (n := 67) (.out (π.pc code 59) (shlR32ClEffect (π.pc code 59) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[59, 63]
    (.letOp (n := 68) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (shlR32ClEffect (π.pc code 59) 2 7) (Reg.operands [.gpr 7, .gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59, 63]
    (.letOp (n := 69) (.out (π.pc code 60) (subR32Imm8Effect (π.pc code 60) 3 7 0x1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (subR32Imm8Effect (π.pc code 60) 3 7 0x1) (Reg.operands [.gpr 7] [])) #v[67]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 57), (1, 63), (3, 3), (4, 4), (5, 5), (6, 61), (7, 69), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b13 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 13)) 55⟩ { target := .local 13, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (cmpM8Imm8Effect (π.pc code 49) 3 (.base 2 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 49) (ForAllInputs (DataLoadPre (π.pc code 49) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 49) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 49) 3 (.base 2 .none) 0x0) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 14, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 11)) 55⟩ { target := .local 11, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movR64R64Effect (π.pc code 44) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR64R64Effect (π.pc code 44) 6 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 45) (subR64R64Effect (π.pc code 45) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (subR64R64Effect (π.pc code 45) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 46) (cmpM8Imm8Effect (π.pc code 46) 3 (.base 6 .none) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 46) (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 46) + BitVec.ofNat 64 3)) 1)) (cmpM8Imm8Effect (π.pc code 46) 3 (.base 6 .none) 0x0) (Reg.operands [.gpr 6] [])) #v[57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b9 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 9)) 55⟩ { target := .local 9, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64R64Effect (π.pc code 39) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64R64Effect (π.pc code 39) 6 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 40) (subR64R64Effect (π.pc code 40) 6 9) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 9] []) (.reg (.gpr 6))) #v[55, 9]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (subR64R64Effect (π.pc code 40) 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[55, 9]
    (.letOp (n := 59) (.out (π.pc code 41) (cmpR64R64Effect (π.pc code 41) 6 0) (EffectPart.reads (.flag .CF) [.gpr 6, .gpr 0] []) (.flag .CF)) #v[57, 0]
    (.letOp (n := 60) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (cmpR64R64Effect (π.pc code 41) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[57, 0]
    (.letOp (n := 61) (.pure (condOp 3)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (movzxR32R8Effect (π.pc code 38) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movzxR32R8Effect (π.pc code 38) 3 0 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movzxR32R8Effect (π.pc code 30) 3 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movzxR32R8Effect (π.pc code 30) 3 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 31) (imulR64R64Effect (π.pc code 31) 4 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (imulR64R64Effect (π.pc code 31) 4 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 32) (addR64M64Effect (π.pc code 32) 0 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 3] []) (.reg (.gpr 0))) #v[0, 3]
    (.letOp (n := 60) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 32) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 32) 0 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 61) (.out (π.pc code 33) (leaR64Effect (π.pc code 33) 2 (.sib 0 (some 2) 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0, .gpr 2] []) (.reg (.gpr 2))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (leaR64Effect (π.pc code 33) 2 (.sib 0 (some 2) 0 (.d8 0xc))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 34) (movR32R32Effect (π.pc code 34) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32R32Effect (π.pc code 34) 2 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 35) (shrR8Effect (π.pc code 35) 3 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (shrR8Effect (π.pc code 35) 3 0 5) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 36) (cmpR8Imm8Effect (π.pc code 36) 4 6 0x9f) (EffectPart.reads (.flag .CF) [.gpr 6] []) (.flag .CF)) #v[6]
    (.letOp (n := 68) (.out (π.pc code 36) (cmpR8Imm8Effect (π.pc code 36) 4 6 0x9f) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 69) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (cmpR8Imm8Effect (π.pc code 36) 4 6 0x9f) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 70) (.pure (condOp 7)) #v[67, 68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 22, RegMap.args [(0, 65), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 67), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 7, RegMap.args [(0, 65), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 67), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (movzxR32M16Effect (π.pc code 23) 4 0 (.base 3 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 23) 4 0 (.base 3 (.d8 0x20))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 24) (leaR64Effect (π.pc code 24) 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (leaR64Effect (π.pc code 24) 2 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 25) (shrR16Effect (π.pc code 25) 4 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (shrR16Effect (π.pc code 25) 4 0 6) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 26) (andR32Imm8Effect (π.pc code 26) 3 0 0x3f) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (andR32Imm8Effect (π.pc code 26) 3 0 0x3f) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 27) (movzxR32M16Effect (π.pc code 27) 4 0 (.sib 2 (some 0) 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 0] []) (.reg (.gpr 0))) #v[57, 61]
    (.letOp (n := 64) (.exec (π.pc code 27) (ForAllInputs (DataLoadPre (π.pc code 27) (fun s => AddrMode.addr (.sib 2 (some 0) 1 .none) s ((π.pc code 27) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 27) 4 0 (.sib 2 (some 0) 1 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 61]
    (.letOp (n := 65) (.out (π.pc code 28) (shlR32Effect (π.pc code 28) 3 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (shlR32Effect (π.pc code 28) 3 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 29) (cdqeEffect (π.pc code 29) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (cdqeEffect (π.pc code 29) 2) (Reg.operands [.gpr 0] [])) #v[65]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 67), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR64M64Effect (π.pc code 19) 0 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 19) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 19) 0 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 20) (andRaxImm32Effect (π.pc code 20) 0xfffff000) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (andRaxImm32Effect (π.pc code 20) 0xfffff000) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 21) (subR64Imm8Effect (π.pc code 21) 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (subR64Imm8Effect (π.pc code 21) 0 0x10) (Reg.operands [.gpr 0] [])) #v[57]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 59), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (cmpMImm32Effect (π.pc code 17) 8 64 (.base 0 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 17) (cmpMImm32Effect (π.pc code 17) 8 64 (.base 0 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 17) + BitVec.ofNat 64 8)) 8)) (cmpMImm32Effect (π.pc code 17) 8 64 (.base 0 (.d8 0x20)) 0xfff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movzxR32M8Effect (π.pc code 9) 5 6 (.base 9 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 9] []) (.reg (.gpr 6))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 9 (.d8 0xfd)) s ((π.pc code 9) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 9) 5 6 (.base 9 (.d8 0xfd))) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 10) (movR64R64Effect (π.pc code 10) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64R64Effect (π.pc code 10) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 11) (movR32R32Effect (π.pc code 11) 2 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR32R32Effect (π.pc code 11) 2 1 6) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 12) (movR32R32Effect (π.pc code 12) 2 5 6) (EffectPart.reads (.reg (.gpr 5)) [.gpr 6] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32R32Effect (π.pc code 12) 2 5 6) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 13) (andR32Imm8Effect (π.pc code 13) 3 1 0x1f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (andR32Imm8Effect (π.pc code 13) 3 1 0x1f) (Reg.operands [.gpr 1] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 14) (andR32Imm8Effect (π.pc code 14) 3 5 0x1f) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (andR32Imm8Effect (π.pc code 14) 3 5 0x1f) (Reg.operands [.gpr 5] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 15) (testM8Imm8Effect (π.pc code 15) 4 (.base 0 (.d8 0x20)) 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 68) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 15) + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect (π.pc code 15) 4 (.base 0 (.d8 0x20)) 0x1f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 69) (.pure (condOp 5)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 5, RegMap.args [(0, 0), (1, 63), (3, 57), (4, 4), (5, 65), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 63), (3, 57), (4, 4), (5, 65), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[4, 13]
    (.letOp (n := 56) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[4, 13]
    (.letOp (n := 57) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 9 7) (EffectPart.reads (.reg (.gpr 9)) [.gpr 7] []) (.reg (.gpr 9))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 9 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[55, 12]
    (.letOp (n := 60) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[55, 12]
    (.letOp (n := 61) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[59, 5]
    (.letOp (n := 62) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[59, 5]
    (.letOp (n := 63) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[61, 3]
    (.letOp (n := 64) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[61, 3]
    (.letOp (n := 65) (.out (π.pc code 7) (subR64Imm8Effect (π.pc code 7) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 66) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm8Effect (π.pc code 7) 4 0x8) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 67) (.out (π.pc code 8) (callEffect (fun _ => (π.sym "get_meta")) (π.pc code 9)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (callEffect (fun _ => (π.sym "get_meta")) (π.pc code 9)) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 69) (.const ⟨64, π.pc code 9⟩) #v[]
    (.terminate (.call ⟨.fn "get_meta", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 67), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (testR64R64Effect (π.pc code 0) 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[7, 7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (testR64R64Effect (π.pc code 0) 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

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

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__libc_free", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40682a : Nat := 0
noncomputable abbrev block_0x406833 : Nat := 1
noncomputable abbrev block_0x406845 : Nat := 2
noncomputable abbrev block_0x40685d : Nat := 3
noncomputable abbrev block_0x406867 : Nat := 4
noncomputable abbrev block_0x406877 : Nat := 5
noncomputable abbrev block_0x406892 : Nat := 6
noncomputable abbrev block_0x4068ad : Nat := 7
noncomputable abbrev block_0x4068b0 : Nat := 8
noncomputable abbrev block_0x4068bb : Nat := 9
noncomputable abbrev block_0x4068bc : Nat := 10
noncomputable abbrev block_0x4068c7 : Nat := 11
noncomputable abbrev block_0x4068c8 : Nat := 12
noncomputable abbrev block_0x4068cd : Nat := 13
noncomputable abbrev block_0x4068ce : Nat := 14
noncomputable abbrev block_0x4068ef : Nat := 15
noncomputable abbrev block_0x4068fb : Nat := 16
noncomputable abbrev block_0x4068fc : Nat := 17
noncomputable abbrev block_0x406900 : Nat := 18
noncomputable abbrev block_0x406906 : Nat := 19
noncomputable abbrev block_0x406914 : Nat := 20
noncomputable abbrev block_0x40691f : Nat := 21
noncomputable abbrev block_0x40692a : Nat := 22
noncomputable abbrev block_0x40692e : Nat := 23
noncomputable abbrev block_0x40692f : Nat := 24
noncomputable abbrev block_0x406938 : Nat := 25
noncomputable abbrev block_0x406939 : Nat := 26
noncomputable abbrev block_0x406943 : Nat := 27
noncomputable abbrev block_0x406949 : Nat := 28
noncomputable abbrev block_0x40694e : Nat := 29
noncomputable abbrev block_0x406960 : Nat := 30
noncomputable abbrev block_0x40696a : Nat := 31
noncomputable abbrev block_0x406978 : Nat := 32
noncomputable abbrev block_0x40697d : Nat := 33
noncomputable abbrev block_0x406982 : Nat := 34
noncomputable abbrev block_0x406993 : Nat := 35
noncomputable abbrev block_0x406999 : Nat := 36
noncomputable abbrev block_0x4069a1 : Nat := 37
noncomputable abbrev block_0x4069a3 : Nat := 38

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 39 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 39 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__libc_free
