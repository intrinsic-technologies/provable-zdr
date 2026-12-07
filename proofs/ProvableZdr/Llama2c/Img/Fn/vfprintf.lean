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
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.MovapsStore
import X86Proofs.Lift.Generated.Footprints.Movdqu
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.vfprintf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x66, 0x0F, 0xEF, 0xC0, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53, 0x48, 0x89,
    0xFB, 0x31, 0xFF, 0x48, 0x81, 0xEC, 0x68, 0x01, 0x00, 0x00, 0x48, 0x89, 0x74, 0x24, 0x10, 0x4C,
    0x8D, 0x64, 0x24, 0x28, 0x4C, 0x8D, 0x74, 0x24, 0x40, 0x0F, 0x29, 0x44, 0x24, 0x40, 0x4C, 0x8D,
    0xAC, 0x24, 0xC0, 0x00, 0x00, 0x00, 0x4D, 0x89, 0xF0, 0x48, 0xC7, 0x44, 0x24, 0x60, 0x00, 0x00,
    0x00, 0x00, 0x4C, 0x89, 0xE9, 0x0F, 0x29, 0x44, 0x24, 0x50, 0xF3, 0x0F, 0x6F, 0x02, 0x0F, 0x11,
    0x44, 0x24, 0x28, 0x48, 0x8B, 0x42, 0x10, 0x4C, 0x89, 0xE2, 0x48, 0x89, 0x44, 0x24, 0x38, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x0F, 0x88, 0x44, 0x01, 0x00, 0x00, 0x8B, 0x83, 0x8C, 0x00,
    0x00, 0x00, 0x31, 0xED, 0x85, 0xC0, 0x0F, 0x89, 0xDC, 0x00, 0x00, 0x00, 0x8B, 0x03, 0x89, 0xC1,
    0x83, 0xE0, 0xDF, 0x83, 0xE1, 0x20, 0x48, 0x83, 0x7B, 0x60, 0x00, 0x89, 0x03, 0x89, 0x4C, 0x24,
    0x0C, 0x0F, 0x85, 0xD0, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x43, 0x58, 0x48, 0xC7, 0x43, 0x60, 0x50,
    0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC0, 0x48, 0x89, 0xDF, 0x48, 0xC7, 0x43, 0x38, 0x00, 0x00,
    0x00, 0x00, 0x41, 0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0x8D, 0x44,
    0x24, 0x70, 0x48, 0x89, 0x43, 0x58, 0x0F, 0x11, 0x43, 0x20, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85,
    0xC0, 0x75, 0x19, 0x48, 0x8B, 0x74, 0x24, 0x10, 0x4D, 0x89, 0xF0, 0x4C, 0x89, 0xE9, 0x4C, 0x89,
    0xE2, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0xC7, 0x48, 0x83, 0x7C, 0x24,
    0x18, 0x00, 0x74, 0x36, 0x31, 0xD2, 0x31, 0xF6, 0x48, 0x89, 0xDF, 0xFF, 0x53, 0x48, 0x48, 0x83,
    0x7B, 0x28, 0x00, 0x0F, 0x84, 0x92, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x18, 0x48, 0xC7,
    0x43, 0x60, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC0, 0x48, 0xC7, 0x43, 0x38, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x89, 0x43, 0x58, 0x0F, 0x11, 0x43, 0x20, 0x8B, 0x03, 0x8B, 0x4C, 0x24, 0x0C,
    0xBA, 0xFF, 0xFF, 0xFF, 0xFF, 0xA8, 0x20, 0x44, 0x0F, 0x45, 0xFA, 0x09, 0xC8, 0x89, 0x03, 0x85,
    0xED, 0x75, 0x63, 0x48, 0x81, 0xC4, 0x68, 0x01, 0x00, 0x00, 0x44, 0x89, 0xF8, 0x5B, 0x5D, 0x41,
    0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x89, 0xC5, 0xE9, 0x15, 0xFF, 0xFF, 0xFF, 0x48, 0x83, 0x7B, 0x20, 0x00, 0x74, 0x1B, 0x48, 0x8B,
    0x74, 0x24, 0x10, 0x4D, 0x89, 0xF0, 0x4C, 0x89, 0xE9, 0x4C, 0x89, 0xE2, 0x48, 0x89, 0xDF, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0xC7, 0xEB, 0xA1, 0x48, 0x89, 0xDF, 0x41, 0x83, 0xCF, 0xFF,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x75, 0x91, 0xEB, 0xD3, 0x41, 0xBF, 0xFF, 0xFF, 0xFF,
    0xFF, 0xE9, 0x63, 0xFF, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0x93,
    0x41, 0xBF, 0xFF, 0xFF, 0xFF, 0xFF, 0xEB, 0x8B]
  instrs := [(0x0, 2), (0x2, 4), (0x6, 2), (0x8, 2), (0xa, 2), (0xc, 1), (0xd, 1), (0xe, 3),
    (0x11, 2), (0x13, 7), (0x1a, 5), (0x1f, 5), (0x24, 5), (0x29, 5), (0x2e, 8), (0x36, 3),
    (0x39, 9), (0x42, 3), (0x45, 5), (0x4a, 4), (0x4e, 5), (0x53, 4), (0x57, 3), (0x5a, 5),
    (0x5f, 5), (0x64, 2), (0x66, 6), (0x6c, 6), (0x72, 2), (0x74, 2), (0x76, 6), (0x7c, 2),
    (0x7e, 2), (0x80, 3), (0x83, 3), (0x86, 5), (0x8b, 2), (0x8d, 4), (0x91, 6), (0x97, 4),
    (0x9b, 8), (0xa3, 4), (0xa7, 3), (0xaa, 8), (0xb2, 6), (0xb8, 5), (0xbd, 5), (0xc2, 4),
    (0xc6, 4), (0xca, 5), (0xcf, 2), (0xd1, 2), (0xd3, 5), (0xd8, 3), (0xdb, 3), (0xde, 3),
    (0xe1, 3), (0xe4, 5), (0xe9, 3), (0xec, 6), (0xf2, 2), (0xf4, 2), (0xf6, 2), (0xf8, 3),
    (0xfb, 3), (0xfe, 5), (0x103, 6), (0x109, 5), (0x10e, 8), (0x116, 4), (0x11a, 8), (0x122, 4),
    (0x126, 4), (0x12a, 2), (0x12c, 4), (0x130, 5), (0x135, 2), (0x137, 4), (0x13b, 2), (0x13d, 2),
    (0x13f, 2), (0x141, 2), (0x143, 7), (0x14a, 3), (0x14d, 1), (0x14e, 1), (0x14f, 2), (0x151, 2),
    (0x153, 2), (0x155, 2), (0x157, 1), (0x158, 3), (0x15b, 5), (0x160, 2), (0x162, 5), (0x167, 5),
    (0x16c, 2), (0x16e, 5), (0x173, 3), (0x176, 3), (0x179, 3), (0x17c, 3), (0x17f, 5), (0x184, 3),
    (0x187, 2), (0x189, 3), (0x18c, 4), (0x190, 5), (0x195, 2), (0x197, 2), (0x199, 2), (0x19b, 6),
    (0x1a1, 5), (0x1a6, 3), (0x1a9, 5), (0x1ae, 2), (0x1b0, 6), (0x1b6, 2)]
  relocs := [⟨0x60, .plt32, "printf_core", (-4)⟩, ⟨0xcb, .plt32, "__towrite", (-4)⟩,
    ⟨0xe5, .plt32, "printf_core", (-4)⟩, ⟨0x15c, .plt32, "__lockfile", (-4)⟩,
    ⟨0x180, .plt32, "printf_core", (-4)⟩, ⟨0x191, .plt32, "__towrite", (-4)⟩,
    ⟨0x1aa, .plt32, "__unlockfile", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x8 (.node 0xe (.node 0x36 (.node 0x7c
    (.node 0xf8 .nil .nil) (.node 0x167 .nil .nil)) (.node 0xc2 (.node 0x13d .nil .nil)
    (.node 0x19b .nil .nil))) (.node 0x5a (.node 0x97 (.node 0x122 .nil .nil)
    (.node 0x184 .nil .nil)) (.node 0xde (.node 0x151 .nil .nil) .nil))) (.node 0x1f (.node 0x4a
    (.node 0x86 (.node 0x109 .nil .nil) (.node 0x176 .nil .nil)) (.node 0xd1
    (.node 0x14a .nil .nil) (.node 0x1ae .nil .nil))) (.node 0x6c (.node 0xaa
    (.node 0x130 .nil .nil) (.node 0x190 .nil .nil)) (.node 0xec (.node 0x158 .nil .nil) .nil))))
    (.node 0xc (.node 0x13 (.node 0x42 (.node 0x80 (.node 0xfe .nil .nil) (.node 0x16e .nil .nil))
    (.node 0xca (.node 0x141 .nil .nil) (.node 0x1a6 .nil .nil))) (.node 0x64 (.node 0xa3
    (.node 0x12a .nil .nil) (.node 0x189 .nil .nil)) (.node 0xe4 (.node 0x155 .nil .nil) .nil)))
    (.node 0x29 (.node 0x53 (.node 0x8d (.node 0x116 .nil .nil) (.node 0x17c .nil .nil))
    (.node 0xd8 (.node 0x14e .nil .nil) (.node 0x1b6 .nil .nil))) (.node 0x74 (.node 0xb8
    (.node 0x137 .nil .nil) (.node 0x197 .nil .nil)) (.node 0xf4 (.node 0x160 .nil .nil) .nil)))))
    (.node 0x6 (.node 0xa (.node 0x11 (.node 0x39 (.node 0x7e (.node 0xfb .nil .nil)
    (.node 0x16c .nil .nil)) (.node 0xc6 (.node 0x13f .nil .nil) (.node 0x1a1 .nil .nil)))
    (.node 0x5f (.node 0x9b (.node 0x126 .nil .nil) (.node 0x187 .nil .nil)) (.node 0xe1
    (.node 0x153 .nil .nil) .nil))) (.node 0x24 (.node 0x4e (.node 0x8b (.node 0x10e .nil .nil)
    (.node 0x179 .nil .nil)) (.node 0xd3 (.node 0x14d .nil .nil) (.node 0x1b0 .nil .nil)))
    (.node 0x72 (.node 0xb2 (.node 0x135 .nil .nil) (.node 0x195 .nil .nil)) (.node 0xf2
    (.node 0x15b .nil .nil) .nil)))) (.node 0xd (.node 0x1a (.node 0x45 (.node 0x83
    (.node 0x103 .nil .nil) (.node 0x173 .nil .nil)) (.node 0xcf (.node 0x143 .nil .nil)
    (.node 0x1a9 .nil .nil))) (.node 0x66 (.node 0xa7 (.node 0x12c .nil .nil)
    (.node 0x18c .nil .nil)) (.node 0xe9 (.node 0x157 .nil .nil) .nil))) (.node 0x2e (.node 0x57
    (.node 0x91 (.node 0x11a .nil .nil) (.node 0x17f .nil .nil)) (.node 0xdb
    (.node 0x14f .nil .nil) .nil)) (.node 0x76 (.node 0xbd (.node 0x13b .nil .nil)
    (.node 0x199 .nil .nil)) (.node 0xf6 (.node 0x162 .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0xd (.node 0x1b (.node 0x34 (.node 0x5b .nil .nil)
    (.node 0x6f .nil .nil)) (.node 0x41 (.node 0x67 .nil .nil) .nil)) (.node 0x27 (.node 0x3b
    (.node 0x5f .nil .nil) (.node 0x73 .nil .nil)) (.node 0x49 (.node 0x6c .nil .nil) .nil)))
    (.node 0x19 (.node 0x1f (.node 0x3a (.node 0x5d .nil .nil) (.node 0x71 .nil .nil)) (.node 0x43
    (.node 0x69 .nil .nil) .nil)) (.node 0x32 (.node 0x3d (.node 0x61 .nil .nil)
    (.node 0x74 .nil .nil)) (.node 0x52 (.node 0x6e .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2] (.node [1, 2, 2, 1, 2, 1, 2, 1, 2, 2, 1, 3]
    (.node [2, 2, 2, 1] (.node [2, 2, 2, 2, 2, 3] (.node [2, 3] .nil .nil)
    (.node [2, 0] .nil .nil)) (.node [2, 1] (.node [2, 0] .nil .nil) .nil))
    (.node [2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 3] (.node [2, 1] (.node [2, 1] .nil .nil)
    (.node [0] .nil .nil)) (.node [2, 2, 2, 2, 2, 2, 1, 2, 1] (.node [2, 1] .nil .nil) .nil)))
    (.node [2, 1] (.node [2, 2, 2, 2, 2, 1, 1, 1] (.node [2] (.node [2, 0] .nil .nil)
    (.node [2, 3] .nil .nil)) (.node [2, 1, 2, 1, 1, 1] (.node [2, 2, 3] .nil .nil) .nil))
    (.node [2, 1] (.node [2, 2, 2, 4] (.node [2, 2, 2, 2, 2, 3] .nil .nil)
    (.node [2, 0] .nil .nil)) (.node [2, 2, 3, 3, 3, 3, 3, 3, 3] (.node [0] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fefc (.node 0x6dff81ffc0defc (.node 0x6dff81ffc0ff5e (.node 0x6dff81ffc0fe39
    (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc07ff8 .nil .nil)) (.node 0x6dff81ffc0fff8
    (.node 0x6dff81ffc07ff9 .nil .nil) .nil)) (.node 0x6dff81ffc07f7e (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81ffc08fd6 .nil .nil)) (.node 0x6dff81ffc0fff8
    (.node 0x6dff81ffc0fff9 .nil .nil) .nil))) (.node 0x6dff81ffc0ffdf (.node 0x6dff81ffc0ff7c
    (.node 0x6dff81ffc07ffb (.node 0x6dff81ffc0ff5d .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil))
    (.node 0x6dff81ffc0fff8 (.node 0x6dff81ffc0ff7f .nil .nil) .nil)) (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc0fe39 .nil .nil) (.node 0x6dff81ffc00fd6 .nil .nil))
    (.node 0x6dff81ffc08fd6 (.node 0x6dff81ffc0fe39 .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 116) (movR32Imm32Effect (π.pc code 116) 6 15 0xffffffff) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 116) (fun s => s.RIP = (π.pc code 116)) (movR32Imm32Effect (π.pc code 116) 6 15 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 14, RegMap.args [(1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b25 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 14, RegMap.args (entryMap (live 25)) 55⟩)

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 113) (movR64R64Effect (π.pc code 113) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 113) (fun s => s.RIP = (π.pc code 113)) (movR64R64Effect (π.pc code 113) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 114) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 115)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 114) (ForAllInputs (DataPushPre (π.pc code 114))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 115)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 115⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 25, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (movR32Imm32Effect (π.pc code 111) 6 15 0xffffffff) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 111) (fun s => s.RIP = (π.pc code 111)) (movR32Imm32Effect (π.pc code 111) 6 15 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 12, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b22 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 18, RegMap.args (entryMap (live 22)) 55⟩)

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (testR32R32Effect (π.pc code 108) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (testR32R32Effect (π.pc code 108) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 22, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 105) (movR64R64Effect (π.pc code 105) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (movR64R64Effect (π.pc code 105) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 106) (orR32Imm8Effect (π.pc code 106) 4 15 0xff) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (orR32Imm8Effect (π.pc code 106) 4 15 0xff) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 107) (callEffect (fun _ => (π.sym "__towrite")) (π.pc code 108)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 107) (ForAllInputs (DataPushPre (π.pc code 107))) (callEffect (fun _ => (π.sym "__towrite")) (π.pc code 108)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 108⟩) #v[]
    (.terminate (.call ⟨.fn "__towrite", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 21, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 103) (movR32R32Effect (π.pc code 103) 3 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movR32R32Effect (π.pc code 103) 3 15 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 97) (movR64M64Effect (π.pc code 97) 6 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 97) (ForAllInputs (DataLoadPre (π.pc code 97) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 97) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 97) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 98) (movR64R64Effect (π.pc code 98) 8 14) (EffectPart.reads (.reg (.gpr 8)) [.gpr 14] []) (.reg (.gpr 8))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (movR64R64Effect (π.pc code 98) 8 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 99) (movR64R64Effect (π.pc code 99) 1 13) (EffectPart.reads (.reg (.gpr 1)) [.gpr 13] []) (.reg (.gpr 1))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 99) (fun s => s.RIP = (π.pc code 99)) (movR64R64Effect (π.pc code 99) 1 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 100) (movR64R64Effect (π.pc code 100) 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 62) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movR64R64Effect (π.pc code 100) 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 63) (.out (π.pc code 101) (movR64R64Effect (π.pc code 101) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 64) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (movR64R64Effect (π.pc code 101) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 65) (.out (π.pc code 102) (callEffect (fun _ => (π.sym "printf_core")) (π.pc code 103)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 102) (ForAllInputs (DataPushPre (π.pc code 102))) (callEffect (fun _ => (π.sym "printf_core")) (π.pc code 103)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 103⟩) #v[]
    (.terminate (.call ⟨.fn "printf_core", RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 65), (5, 5), (6, 55), (7, 63), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 95) (cmpMImm8Effect (π.pc code 95) 5 64 (.base 3 (.d8 0x20)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 95) (ForAllInputs (DataLoadPre (π.pc code 95) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 95) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 95) 5 64 (.base 3 (.d8 0x20)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (movR32R32Effect (π.pc code 93) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (movR32R32Effect (π.pc code 93) 2 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 91) (movR64R64Effect (π.pc code 91) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (movR64R64Effect (π.pc code 91) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 92) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 93)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 92) (ForAllInputs (DataPushPre (π.pc code 92))) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 93)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 93⟩) #v[]
    (.terminate (.call ⟨.fn "__lockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 16, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (addR64Imm32Effect (π.pc code 82) 4 0x168) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (addR64Imm32Effect (π.pc code 82) 4 0x168) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 83) (movR32R32Effect (π.pc code 83) 3 0 15) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR32R32Effect (π.pc code 83) 3 0 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 84) (popR64Effect (π.pc code 84) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 60) (.out (π.pc code 84) (popR64Effect (π.pc code 84) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 61) (.exec (π.pc code 84) (ForAllInputs (DataPopPre (π.pc code 84))) (popR64Effect (π.pc code 84) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 62) (.out (π.pc code 85) (popR64Effect (π.pc code 85) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 85) (popR64Effect (π.pc code 85) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 85) (ForAllInputs (DataPopPre (π.pc code 85))) (popR64Effect (π.pc code 85) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 86) (popR64Effect (π.pc code 86) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 86) (popR64Effect (π.pc code 86) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 86) (ForAllInputs (DataPopPre (π.pc code 86))) (popR64Effect (π.pc code 86) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 87) (popR64Effect (π.pc code 87) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[66]
    (.letOp (n := 69) (.out (π.pc code 87) (popR64Effect (π.pc code 87) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 87) (ForAllInputs (DataPopPre (π.pc code 87))) (popR64Effect (π.pc code 87) 2 13) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 71) (.out (π.pc code 88) (popR64Effect (π.pc code 88) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[69]
    (.letOp (n := 72) (.out (π.pc code 88) (popR64Effect (π.pc code 88) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 73) (.exec (π.pc code 88) (ForAllInputs (DataPopPre (π.pc code 88))) (popR64Effect (π.pc code 88) 2 14) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 74) (.out (π.pc code 89) (popR64Effect (π.pc code 89) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[72]
    (.letOp (n := 75) (.out (π.pc code 89) (popR64Effect (π.pc code 89) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[72]
    (.letOp (n := 76) (.exec (π.pc code 89) (ForAllInputs (DataPopPre (π.pc code 89))) (popR64Effect (π.pc code 89) 2 15) (Reg.operands [.gpr 4] [])) #v[72]
    (.letOp (n := 77) (.out (π.pc code 90) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[75]
    (.letOp (n := 78) (.out (π.pc code 90) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[75]
    (.letOp (n := 79) (.exec (π.pc code 90) (ForAllInputs (DataRetPre (π.pc code 90))) (retEffect) (Reg.operands [.gpr 4] [])) #v[75]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 1), (2, 2), (3, 59), (4, 78), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 68), (14, 71), (15, 74), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80) (some ⟨77, by decide⟩)))))))))))))))))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 73) (movR32M32LowEffect (π.pc code 73) 0 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 73) (ForAllInputs (DataLoadPre (π.pc code 73) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 73) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 73) 0 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 74) (movR32M32LowEffect (π.pc code 74) 1 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 4] []) (.reg (.gpr 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 74) (ForAllInputs (DataLoadPre (π.pc code 74) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 74) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 74) 1 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 75) (movR32Imm32Effect (π.pc code 75) 5 2 0xffffffff) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (movR32Imm32Effect (π.pc code 75) 5 2 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 76) (testAlImm8Effect (π.pc code 76) 0x20) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (testAlImm8Effect (π.pc code 76) 0x20) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 77) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 77) 4 15 2)) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 15))) #v[15, 59, 61]
    (.letOp (n := 64) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 77) 4 15 2)) (Reg.operands [.gpr 15, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[15, 59, 61]
    (.letOp (n := 65) (.out (π.pc code 78) (orR32R32Effect (π.pc code 78) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[55, 57]
    (.letOp (n := 66) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (orR32R32Effect (π.pc code 78) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[55, 57]
    (.letOp (n := 67) (.exec (π.pc code 79) (ForAllInputs (DataStorePre (π.pc code 79) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 79) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 79) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 68) (.out (π.pc code 80) (testR32R32Effect (π.pc code 80) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 69) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (testR32R32Effect (π.pc code 80) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 70) (.pure (condOp 5)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 24, RegMap.args [(0, 65), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 14, RegMap.args [(0, 65), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (movR64M64Effect (π.pc code 67) 0 (.sib 4 none 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 67) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 67) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 68) (ForAllInputs (DataStorePre (π.pc code 68) (fun s => AddrMode.addr (.base 3 (.d8 0x60)) s ((π.pc code 68) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 68) (.base 3 (.d8 0x60)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.out (π.pc code 69) (pxorXmmXmmEffect (π.pc code 69) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 59) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (pxorXmmXmmEffect (π.pc code 69) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 60) (.exec (π.pc code 70) (ForAllInputs (DataStorePre (π.pc code 70) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 70) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 70) (.base 3 (.d8 0x38)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 71) (ForAllInputs (DataStorePre (π.pc code 71) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((π.pc code 71) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 71) 0 (.base 3 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 62) (.exec (π.pc code 72) (ForAllInputs (DataStorePre (π.pc code 72) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 72) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 72) 4 0 (.base 3 (.d8 0x20))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[58, 3]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (cmpMImm8Effect (π.pc code 65) 5 64 (.base 3 (.d8 0x28)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 65) (ForAllInputs (DataLoadPre (π.pc code 65) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 65) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 65) 5 64 (.base 3 (.d8 0x28)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 23, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 12, RegMap.args [(3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (xorR32R32Effect (π.pc code 61) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (xorR32R32Effect (π.pc code 61) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 62) (xorR32R32Effect (π.pc code 62) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (xorR32R32Effect (π.pc code 62) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 63) (movR64R64Effect (π.pc code 63) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (movR64R64Effect (π.pc code 63) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 64) (callEffect (callMemPtr (π.pc code 64) (.base 3 (.d8 0x48))) ((π.pc code 64) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (EffectPart.reads (.target) [.gpr 4, .gpr 3] []) (.target)) #v[4, 3]
    (.letOp (n := 62) (.out (π.pc code 64) (callEffect (callMemPtr (π.pc code 64) (.base 3 (.d8 0x48))) ((π.pc code 64) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 63) (.exec (π.pc code 64) (ForAllInputs (DataCallMemPre (π.pc code 64) (.base 3 (.d8 0x48)))) (callEffect (callMemPtr (π.pc code 64) (.base 3 (.d8 0x48))) ((π.pc code 64) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 64) (.const ⟨64, π.pc code 65⟩) #v[]
    (.terminate (.switchCall ⟨61, by decide⟩ (VM.functionEdges π ["__stdio_write", "__stdout_write", "sn_write"] (RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 62), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65)) { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (cmpMImm8Effect (π.pc code 59) 6 64 (.sib 4 none 0 (.d8 0x18)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 59) + BitVec.ofNat 64 6)) 8)) (cmpMImm8Effect (π.pc code 59) 6 64 (.sib 4 none 0 (.d8 0x18)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 13, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 58) (movR32R32Effect (π.pc code 58) 3 15 0) (EffectPart.reads (.reg (.gpr 15)) [.gpr 0] []) (.reg (.gpr 15))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR32R32Effect (π.pc code 58) 3 15 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (movR64M64Effect (π.pc code 52) 6 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 52) (ForAllInputs (DataLoadPre (π.pc code 52) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 52) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 52) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 53) (movR64R64Effect (π.pc code 53) 8 14) (EffectPart.reads (.reg (.gpr 8)) [.gpr 14] []) (.reg (.gpr 8))) #v[14]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR64R64Effect (π.pc code 53) 8 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 59) (.out (π.pc code 54) (movR64R64Effect (π.pc code 54) 1 13) (EffectPart.reads (.reg (.gpr 1)) [.gpr 13] []) (.reg (.gpr 1))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR64R64Effect (π.pc code 54) 1 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 55) (movR64R64Effect (π.pc code 55) 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 62) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR64R64Effect (π.pc code 55) 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 63) (.out (π.pc code 56) (movR64R64Effect (π.pc code 56) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 64) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movR64R64Effect (π.pc code 56) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 65) (.out (π.pc code 57) (callEffect (fun _ => (π.sym "printf_core")) (π.pc code 58)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 66) (.exec (π.pc code 57) (ForAllInputs (DataPushPre (π.pc code 57))) (callEffect (fun _ => (π.sym "printf_core")) (π.pc code 58)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 67) (.const ⟨64, π.pc code 58⟩) #v[]
    (.terminate (.call ⟨.fn "printf_core", RegMap.args [(0, 0), (1, 59), (2, 61), (3, 3), (4, 65), (5, 5), (6, 55), (7, 63), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 67) }))))))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (testR32R32Effect (π.pc code 50) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (testR32R32Effect (π.pc code 50) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64M64Effect (π.pc code 39) 0 (.base 3 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 39) 0 (.base 3 (.d8 0x58))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 3 (.d8 0x60)) s ((π.pc code 40) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 40) (.base 3 (.d8 0x60)) 0x50) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.out (π.pc code 41) (pxorXmmXmmEffect (π.pc code 41) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 59) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (pxorXmmXmmEffect (π.pc code 41) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 60) (.out (π.pc code 42) (movR64R64Effect (π.pc code 42) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 61) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR64R64Effect (π.pc code 42) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 43) (ForAllInputs (DataStorePre (π.pc code 43) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 43) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 43) (.base 3 (.d8 0x38)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 44) (movR32Imm32Effect (π.pc code 44) 6 15 0xffffffff) (EffectPart.reads (.reg (.gpr 15)) [] []) (.reg (.gpr 15))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR32Imm32Effect (π.pc code 44) 6 15 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.exec (π.pc code 45) (ForAllInputs (DataStorePre (π.pc code 45) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 45) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 45) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[55, 4]
    (.letOp (n := 66) (.out (π.pc code 46) (leaR64Effect (π.pc code 46) 0 (.sib 4 none 0 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 67) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (leaR64Effect (π.pc code 46) 0 (.sib 4 none 0 (.d8 0x70))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 47) (ForAllInputs (DataStorePre (π.pc code 47) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((π.pc code 47) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 47) 0 (.base 3 (.d8 0x58))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[66, 3]
    (.letOp (n := 69) (.exec (π.pc code 48) (ForAllInputs (DataStorePre (π.pc code 48) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 48) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 48) 4 0 (.base 3 (.d8 0x20))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[58, 3]
    (.letOp (n := 70) (.out (π.pc code 49) (callEffect (fun _ => (π.sym "__towrite")) (π.pc code 50)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 49) (ForAllInputs (DataPushPre (π.pc code 49))) (callEffect (fun _ => (π.sym "__towrite")) (π.pc code 50)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 50⟩) #v[]
    (.terminate (.call ⟨.fn "__towrite", RegMap.args [(0, 66), (1, 1), (2, 2), (3, 3), (4, 70), (5, 5), (6, 6), (7, 60), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 63), (22, 22), (23, 58), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 72) })))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movR32M32LowEffect (π.pc code 31) 0 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 31) (ForAllInputs (DataLoadPre (π.pc code 31) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 31) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 31) 0 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 32) (movR32R32Effect (π.pc code 32) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR32R32Effect (π.pc code 32) 2 1 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 33) (andR32Imm8Effect (π.pc code 33) 3 0 0xdf) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (andR32Imm8Effect (π.pc code 33) 3 0 0xdf) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 34) (andR32Imm8Effect (π.pc code 34) 3 1 0x20) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (andR32Imm8Effect (π.pc code 34) 3 1 0x20) (Reg.operands [.gpr 1] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 35) (cmpMImm8Effect (π.pc code 35) 5 64 (.base 3 (.d8 0x60)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 64) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.base 3 (.d8 0x60)) s ((π.pc code 35) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 35) 5 64 (.base 3 (.d8 0x60)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 65) (.exec (π.pc code 36) (ForAllInputs (DataStorePre (π.pc code 36) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 36) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 36) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 66) (.exec (π.pc code 37) (ForAllInputs (DataStorePre (π.pc code 37) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 37) + BitVec.ofNat 64 4)) 4)) (movM32R32LowEffect (π.pc code 37) 1 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[61, 4]
    (.letOp (n := 67) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 67) ⟨.local 17, RegMap.args [(0, 59), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 5, RegMap.args [(0, 59), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (movR32M32LowEffect (π.pc code 27) 0 (.base 3 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 27) (ForAllInputs (DataLoadPre (π.pc code 27) (fun s => AddrMode.addr (.base 3 (.d32 0x8c)) s ((π.pc code 27) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 27) 0 (.base 3 (.d32 0x8c))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 28) (xorR32R32Effect (π.pc code 28) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (xorR32R32Effect (π.pc code 28) 2 5 5) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 29) (testR32R32Effect (π.pc code 29) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (testR32R32Effect (π.pc code 29) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 9)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 15, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (testR32R32Effect (π.pc code 25) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (testR32R32Effect (π.pc code 25) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 13) (ForAllInputs (DataAlignedStorePre (π.pc code 13) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x40)) s ((π.pc code 13) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 13) 5 0 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[23, 4]
    (.letOp (n := 56) (.out (π.pc code 14) (leaR64Effect (π.pc code 14) 13 (.sib 4 none 0 (.d32 0xc0))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (leaR64Effect (π.pc code 14) 13 (.sib 4 none 0 (.d32 0xc0))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 8 14) (EffectPart.reads (.reg (.gpr 8)) [.gpr 14] []) (.reg (.gpr 8))) #v[14]
    (.letOp (n := 59) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 8 14) (Reg.operands [.gpr 14] [])) #v[14]
    (.letOp (n := 60) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x60)) s ((π.pc code 16) + BitVec.ofNat 64 9)) 8)) (movM64Imm32Effect (π.pc code 16) (.sib 4 none 0 (.d8 0x60)) 0x0) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 17) (movR64R64Effect (π.pc code 17) 1 13) (EffectPart.reads (.reg (.gpr 1)) [.gpr 13] []) (.reg (.gpr 1))) #v[56]
    (.letOp (n := 62) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 1 13) (Reg.operands [.gpr 13] [])) #v[56]
    (.letOp (n := 63) (.exec (π.pc code 18) (ForAllInputs (DataAlignedStorePre (π.pc code 18) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x50)) s ((π.pc code 18) + BitVec.ofNat 64 5)) 16 16)) (movapsM128XmmEffect (π.pc code 18) 5 0 (.sib 4 none 0 (.d8 0x50))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[23, 4]
    (.letOp (n := 64) (.out (π.pc code 19) (movdquXmmM128Effect (π.pc code 19) 4 0 (.base 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 2] []) (.reg (.xmm 0))) #v[2]
    (.letOp (n := 65) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 19) + BitVec.ofNat 64 4)) 16)) (movdquXmmM128Effect (π.pc code 19) 4 0 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 66) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 20) + BitVec.ofNat 64 5)) 16)) (movupsM128XmmEffect (π.pc code 20) 5 0 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[64, 4]
    (.letOp (n := 67) (.out (π.pc code 21) (movR64M64Effect (π.pc code 21) 0 (.base 2 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 68) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.base 2 (.d8 0x10)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 21) 0 (.base 2 (.d8 0x10))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 69) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 70) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 71) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x38)) s ((π.pc code 23) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 23) 0 (.sib 4 none 0 (.d8 0x38))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[67, 4]
    (.letOp (n := 72) (.out (π.pc code 24) (callEffect (fun _ => (π.sym "printf_core")) (π.pc code 25)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 73) (.exec (π.pc code 24) (ForAllInputs (DataPushPre (π.pc code 24))) (callEffect (fun _ => (π.sym "printf_core")) (π.pc code 25)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 74) (.const ⟨64, π.pc code 25⟩) #v[]
    (.terminate (.call ⟨.fn "printf_core", RegMap.args [(0, 67), (1, 61), (2, 69), (3, 3), (4, 72), (5, 5), (6, 6), (7, 7), (8, 58), (9, 9), (10, 10), (11, 11), (12, 12), (13, 56), (14, 14), (15, 15), (22, 22), (23, 64), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 74) })))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pxorXmmXmmEffect (π.pc code 1) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (pxorXmmXmmEffect (π.pc code 1) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[63, 5]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[63, 5]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[65, 3]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[65, 3]
    (.letOp (n := 69) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 71) (.out (π.pc code 8) (xorR32R32Effect (π.pc code 8) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (xorR32R32Effect (π.pc code 8) 2 7 7) (Reg.operands [] [])) #v[]
    (.letOp (n := 73) (.out (π.pc code 9) (subR64Imm32Effect (π.pc code 9) 4 0x168) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (subR64Imm32Effect (π.pc code 9) 4 0x168) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 75) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 10) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 10) 6 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 73]
    (.letOp (n := 76) (.out (π.pc code 11) (leaR64Effect (π.pc code 11) 12 (.sib 4 none 0 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (leaR64Effect (π.pc code 11) 12 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 4] [])) #v[73]
    (.letOp (n := 78) (.out (π.pc code 12) (leaR64Effect (π.pc code 12) 14 (.sib 4 none 0 (.d8 0x40))) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[73]
    (.letOp (n := 79) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (leaR64Effect (π.pc code 12) 14 (.sib 4 none 0 (.d8 0x40))) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.br ⟨.local 1, RegMap.args [(2, 2), (3, 69), (4, 73), (5, 5), (6, 6), (7, 71), (9, 9), (10, 10), (11, 11), (12, 76), (13, 13), (14, 78), (15, 15), (22, 22), (23, 57), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) (.node
    (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) .nil .nil) (.node (b25 π) .nil .nil)) (.node (b13 π) (.node
    (b21 π) .nil .nil) .nil))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil)
    (.node (b24 π) .nil .nil)) (.node (b12 π) (.node (b20 π) .nil .nil) .nil)) (.node (b6 π)
    (.node (b10 π) (.node (b18 π) .nil .nil) (.node (b26 π) .nil .nil)) (.node (b14 π) (.node
    (b22 π) .nil .nil) .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"vfprintf", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40bcfd : Nat := 0
noncomputable abbrev block_0x40bd26 : Nat := 1
noncomputable abbrev block_0x40bd61 : Nat := 2
noncomputable abbrev block_0x40bd69 : Nat := 3
noncomputable abbrev block_0x40bd79 : Nat := 4
noncomputable abbrev block_0x40bd94 : Nat := 5
noncomputable abbrev block_0x40bdcc : Nat := 6
noncomputable abbrev block_0x40bdd0 : Nat := 7
noncomputable abbrev block_0x40bde6 : Nat := 8
noncomputable abbrev block_0x40bde9 : Nat := 9
noncomputable abbrev block_0x40bdf1 : Nat := 10
noncomputable abbrev block_0x40bdfb : Nat := 11
noncomputable abbrev block_0x40be06 : Nat := 12
noncomputable abbrev block_0x40be27 : Nat := 13
noncomputable abbrev block_0x40be40 : Nat := 14
noncomputable abbrev block_0x40be55 : Nat := 15
noncomputable abbrev block_0x40be5d : Nat := 16
noncomputable abbrev block_0x40be64 : Nat := 17
noncomputable abbrev block_0x40be6b : Nat := 18
noncomputable abbrev block_0x40be81 : Nat := 19
noncomputable abbrev block_0x40be86 : Nat := 20
noncomputable abbrev block_0x40be92 : Nat := 21
noncomputable abbrev block_0x40be96 : Nat := 22
noncomputable abbrev block_0x40be98 : Nat := 23
noncomputable abbrev block_0x40bea3 : Nat := 24
noncomputable abbrev block_0x40beab : Nat := 25
noncomputable abbrev block_0x40bead : Nat := 26

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 27 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 27 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.vfprintf
