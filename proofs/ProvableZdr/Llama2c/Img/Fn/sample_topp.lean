/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Cvtsi2ss
import X86Proofs.Lift.Generated.Footprints.Divss
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.sample_topp

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x8D, 0x46, 0xFF, 0x66, 0x0F, 0xEF, 0xD2, 0x55, 0xF3, 0x0F, 0x2A, 0xD0, 0x53, 0x48,
    0x89, 0xD3, 0x48, 0x83, 0xEC, 0x10, 0xF3, 0x0F, 0x10, 0x1D, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F,
    0x5C, 0xD8, 0xF3, 0x0F, 0x5E, 0xDA, 0x85, 0xF6, 0x0F, 0x8E, 0x3A, 0x01, 0x00, 0x00, 0x48, 0x89,
    0xF9, 0x48, 0x63, 0xF6, 0x31, 0xC0, 0x31, 0xED, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66,
    0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0xF3, 0x0F, 0x10, 0x14, 0x81, 0x0F, 0x2F, 0xD3, 0x72, 0x11, 0x48, 0x63, 0xD5, 0x83, 0xC5, 0x01,
    0x48, 0x8D, 0x14, 0xD3, 0x89, 0x42, 0x04, 0xF3, 0x0F, 0x11, 0x12, 0x48, 0x83, 0xC0, 0x01, 0x48,
    0x39, 0xC6, 0x75, 0xDC, 0x4C, 0x63, 0xE5, 0xB9, 0x40, 0x15, 0x40, 0x00, 0xBA, 0x08, 0x00, 0x00,
    0x00, 0x48, 0x89, 0xDF, 0x4C, 0x89, 0xE6, 0xF3, 0x0F, 0x11, 0x4C, 0x24, 0x08, 0xF3, 0x0F, 0x11,
    0x44, 0x24, 0x0C, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xED, 0xF3, 0x0F, 0x10, 0x4C, 0x24, 0x08,
    0x0F, 0x84, 0xCF, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x10, 0x44, 0x24, 0x0C, 0x31, 0xC0, 0x66, 0x0F,
    0xEF, 0xD2, 0xEB, 0x25, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66,
    0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x48, 0x83, 0xC0, 0x01, 0x49, 0x39, 0xC4, 0x74, 0x57, 0xF3, 0x0F, 0x58, 0x14, 0xC3, 0x0F, 0x2F,
    0xD0, 0x76, 0xED, 0xF3, 0x0F, 0x59, 0xD1, 0x83, 0xF8, 0xFF, 0x0F, 0x84, 0x7C, 0x00, 0x00, 0x00,
    0x48, 0x89, 0xDA, 0x31, 0xC9, 0x66, 0x0F, 0xEF, 0xC0, 0xEB, 0x20, 0x66, 0x66, 0x2E, 0x0F, 0x1F,
    0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x83, 0xC1, 0x01, 0x48, 0x83, 0xC2, 0x08, 0x39, 0xC1, 0x7F, 0x25, 0xF3, 0x0F, 0x58, 0x02, 0x0F,
    0x2F, 0xC2, 0x76, 0xEC, 0x8B, 0x42, 0x04, 0x48, 0x83, 0xC4, 0x10, 0x5B, 0x5D, 0x41, 0x5C, 0xC3,
    0xF3, 0x0F, 0x59, 0xD1, 0x8D, 0x45, 0xFF, 0xEB, 0xB7, 0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x98, 0x48, 0xC1, 0xE0, 0x03, 0x8B, 0x44, 0x03, 0x04, 0x48, 0x83, 0xC4, 0x10, 0x5B, 0x5D,
    0x41, 0x5C, 0xC3, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0xB9, 0x40, 0x15, 0x40, 0x00, 0xBA, 0x08, 0x00,
    0x00, 0x00, 0x31, 0xF6, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0xC7, 0xC0, 0xF8,
    0xFF, 0xFF, 0xFF, 0xEB, 0xD1, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0x66, 0x0F, 0xEF, 0xD2, 0xE9, 0x60,
    0xFF, 0xFF, 0xFF]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 4), (0x9, 1), (0xa, 4), (0xe, 1), (0xf, 3), (0x12, 4),
    (0x16, 8), (0x1e, 4), (0x22, 4), (0x26, 2), (0x28, 6), (0x2e, 3), (0x31, 3), (0x34, 2),
    (0x36, 2), (0x38, 11), (0x43, 11), (0x4e, 11), (0x59, 7), (0x60, 5), (0x65, 3), (0x68, 2),
    (0x6a, 3), (0x6d, 3), (0x70, 4), (0x74, 3), (0x77, 4), (0x7b, 4), (0x7f, 3), (0x82, 2),
    (0x84, 3), (0x87, 5), (0x8c, 5), (0x91, 3), (0x94, 3), (0x97, 6), (0x9d, 6), (0xa3, 5),
    (0xa8, 2), (0xaa, 6), (0xb0, 6), (0xb6, 6), (0xbc, 2), (0xbe, 4), (0xc2, 2), (0xe0, 4),
    (0xe4, 3), (0xe7, 2), (0xe9, 5), (0xee, 3), (0xf1, 2), (0xf3, 4), (0xf7, 3), (0xfa, 6),
    (0x100, 3), (0x103, 2), (0x105, 4), (0x109, 2), (0x120, 3), (0x123, 4), (0x127, 2), (0x129, 2),
    (0x12b, 4), (0x12f, 3), (0x132, 2), (0x134, 3), (0x137, 4), (0x13b, 1), (0x13c, 1), (0x13d, 2),
    (0x13f, 1), (0x140, 4), (0x144, 3), (0x147, 2), (0x150, 2), (0x152, 4), (0x156, 4), (0x15a, 4),
    (0x15e, 1), (0x15f, 1), (0x160, 2), (0x162, 1), (0x168, 5), (0x16d, 5), (0x172, 2), (0x174, 3),
    (0x177, 5), (0x17c, 7), (0x183, 2), (0x185, 5), (0x18a, 4), (0x18e, 5)]
  relocs := [⟨0x1a, .pc32, ".rodata", 1948⟩, ⟨0xa4, .plt32, "qsort", (-4)⟩,
    ⟨0x178, .plt32, "qsort", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x9 (.node 0x12 (.node 0x34 (.node 0x82
    (.node 0x129 .nil .nil) .nil) (.node 0xe0 (.node 0x15a .nil .nil) .nil)) (.node 0x68
    (.node 0xa3 (.node 0x13d .nil .nil) .nil) (.node 0xfa (.node 0x174 .nil .nil) .nil)))
    (.node 0x26 (.node 0x4e (.node 0x91 (.node 0x134 .nil .nil) .nil) (.node 0xee
    (.node 0x162 .nil .nil) .nil)) (.node 0x74 (.node 0xb6 (.node 0x147 .nil .nil) .nil)
    (.node 0x109 (.node 0x185 .nil .nil) .nil)))) (.node 0xe (.node 0x1e (.node 0x38 (.node 0x87
    (.node 0x12f .nil .nil) .nil) (.node 0xe7 (.node 0x15f .nil .nil) .nil)) (.node 0x6d
    (.node 0xaa (.node 0x140 .nil .nil) .nil) (.node 0x103 (.node 0x17c .nil .nil) .nil)))
    (.node 0x2e (.node 0x60 (.node 0x97 (.node 0x13b .nil .nil) .nil) (.node 0xf3
    (.node 0x16d .nil .nil) .nil)) (.node 0x7b (.node 0xbe (.node 0x152 .nil .nil) .nil)
    (.node 0x123 (.node 0x18e .nil .nil) .nil))))) (.node 0x5 (.node 0xa (.node 0x16 (.node 0x36
    (.node 0x84 (.node 0x12b .nil .nil) .nil) (.node 0xe4 (.node 0x15e .nil .nil) .nil))
    (.node 0x6a (.node 0xa8 (.node 0x13f .nil .nil) .nil) (.node 0x100
    (.node 0x177 .nil .nil) .nil))) (.node 0x28 (.node 0x59 (.node 0x94
    (.node 0x137 .nil .nil) .nil) (.node 0xf1 (.node 0x168 .nil .nil) .nil)) (.node 0x77
    (.node 0xbc (.node 0x150 .nil .nil) .nil) (.node 0x120 (.node 0x18a .nil .nil) .nil))))
    (.node 0xf (.node 0x22 (.node 0x43 (.node 0x8c (.node 0x132 .nil .nil) .nil) (.node 0xe9
    (.node 0x160 .nil .nil) .nil)) (.node 0x70 (.node 0xb0 (.node 0x144 .nil .nil) .nil)
    (.node 0x105 (.node 0x183 .nil .nil) .nil))) (.node 0x31 (.node 0x65 (.node 0x9d
    (.node 0x13c .nil .nil) .nil) (.node 0xf7 (.node 0x172 .nil .nil) .nil)) (.node 0x7f
    (.node 0xc2 (.node 0x156 .nil .nil) .nil) (.node 0x127 .nil .nil))))))
  firsts := (.node 0x0 (.node 0xd (.node 0x18 (.node 0x2b (.node 0x49 .nil .nil) .nil) (.node 0x38
    (.node 0x59 .nil .nil) .nil)) (.node 0x20 (.node 0x32 (.node 0x4e .nil .nil) .nil)
    (.node 0x40 .nil .nil))) (.node 0x15 (.node 0x1d (.node 0x2f (.node 0x4c .nil .nil) .nil)
    (.node 0x3c (.node 0x5b .nil .nil) .nil)) (.node 0x28 (.node 0x35 (.node 0x54 .nil .nil) .nil)
    (.node 0x43 .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 3, 2, 2, 2, 2, 3, 3, 4, 1] (.node [2, 2, 2, 2, 1, 1, 1, 1]
    (.node [2, 2, 2, 1, 1] (.node [2, 2, 2, 0] (.node [3, 2, 0] .nil .nil) .nil)
    (.node [2, 2, 2, 0] (.node [2, 0] .nil .nil) .nil)) (.node [2, 2, 2, 2, 2, 1, 1, 3]
    (.node [3, 4, 1] (.node [2, 2, 3, 3, 3, 3] .nil .nil) .nil) (.node [3, 4, 1] .nil .nil)))
    (.node [2, 3, 1] (.node [2, 2, 1] (.node [2, 2, 1] (.node [2, 2] .nil .nil) .nil)
    (.node [2, 2, 4, 1] (.node [2, 2, 0] .nil .nil) .nil)) (.node [2, 2, 1] (.node [3, 2, 1]
    (.node [2, 2, 2, 2, 3] .nil .nil) .nil) (.node [2, 2, 3, 3, 3, 3] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81fbc0fffc (.node 0x6dff81fdc0efd8 (.node 0x6dff81ffc0ef7b (.node 0x6dff81ff40fffe
    (.node 0x6dff81ffc0eff8 .nil .nil) .nil) (.node 0x6dff81ffc0efd9
    (.node 0x6dff81ffc0efde .nil .nil) .nil)) (.node 0x6dff81ffc0ef39 (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0efdf .nil .nil) .nil) (.node 0x6dff81ffc0efdf .nil .nil)))
    (.node 0x6dff81fdc0ef7b (.node 0x6dff81ffc0ef7b (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0efdf .nil .nil) .nil) (.node 0x6dff81ffc0efdf
    (.node 0x6dff81ffc0efde .nil .nil) .nil)) (.node 0x6dff81fec0fffe (.node 0x6dff81ffc0efdf
    (.node 0x6dff81ffc0ff39 .nil .nil) .nil) (.node 0x6dff81ffc0efd6 .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 91) (movR32Imm32Effect (π.pc code 91) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (movR32Imm32Effect (π.pc code 91) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 92) (pxorXmmXmmEffect (π.pc code 92) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 58) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (pxorXmmXmmEffect (π.pc code 92) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (movR64Imm32Effect (π.pc code 89) 0 0xfffffff8) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (movR64Imm32Effect (π.pc code 89) 0 0xfffffff8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (movR32Imm32Effect (π.pc code 84) 5 1 0x401540) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR32Imm32Effect (π.pc code 84) 5 1 0x401540) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 85) (movR32Imm32Effect (π.pc code 85) 5 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (movR32Imm32Effect (π.pc code 85) 5 2 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 86) (xorR32R32Effect (π.pc code 86) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (xorR32R32Effect (π.pc code 86) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 87) (movR64R64Effect (π.pc code 87) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (movR64R64Effect (π.pc code 87) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 88) (callEffect (fun _ => (π.sym "qsort")) (π.pc code 89)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 88) (ForAllInputs (DataPushPre (π.pc code 88))) (callEffect (fun _ => (π.sym "qsort")) (π.pc code 89)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 89⟩) #v[]
    (.terminate (.call ⟨.fn "qsort", RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 63), (5, 5), (6, 59), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 78) (movR32M32LowEffect (π.pc code 78) 0 (.sib 3 (some 0) 0 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3, .gpr 0] []) (.reg (.gpr 0))) #v[3, 0]
    (.letOp (n := 56) (.exec (π.pc code 78) (ForAllInputs (DataLoadPre (π.pc code 78) (fun s => AddrMode.addr (.sib 3 (some 0) 0 (.d8 0x4)) s ((π.pc code 78) + BitVec.ofNat 64 4)) 4)) (movR32M32LowEffect (π.pc code 78) 0 (.sib 3 (some 0) 0 (.d8 0x4))) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.letOp (n := 57) (.out (π.pc code 79) (addR64Imm8Effect (π.pc code 79) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (addR64Imm8Effect (π.pc code 79) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 80) (popR64Effect (π.pc code 80) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 60) (.out (π.pc code 80) (popR64Effect (π.pc code 80) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 80) (ForAllInputs (DataPopPre (π.pc code 80))) (popR64Effect (π.pc code 80) 1 3) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 62) (.out (π.pc code 81) (popR64Effect (π.pc code 81) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 81) (popR64Effect (π.pc code 81) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 81) (ForAllInputs (DataPopPre (π.pc code 81))) (popR64Effect (π.pc code 81) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 82) (popR64Effect (π.pc code 82) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 82) (popR64Effect (π.pc code 82) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 82) (ForAllInputs (DataPopPre (π.pc code 82))) (popR64Effect (π.pc code 82) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 83) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[66]
    (.letOp (n := 69) (.out (π.pc code 83) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 83) (ForAllInputs (DataRetPre (π.pc code 83))) (retEffect) (Reg.operands [.gpr 4] [])) #v[66]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71) (some ⟨68, by decide⟩))))))))))))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (cdqeEffect (π.pc code 76) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (cdqeEffect (π.pc code 76) 2) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 77) (shlR64Effect (π.pc code 77) 4 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (shlR64Effect (π.pc code 77) 4 0 3) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 73) (mulssXmmXmmEffect (π.pc code 73) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[25, 24, 39]
    (.letOp (n := 56) (.out (π.pc code 73) (mulssXmmXmmEffect (π.pc code 73) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[25, 24, 39]
    (.letOp (n := 57) (.exec (π.pc code 73) (FpMasked (fun s => s.RIP = (π.pc code 73))) (mulssXmmXmmEffect (π.pc code 73) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[25, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 74) (leaR32Effect (π.pc code 74) 3 0 (.base 5 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 59) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (leaR32Effect (π.pc code 74) 3 0 (.base 5 (.d8 0xff))) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 56), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (movR32M32LowEffect (π.pc code 67) 0 (.base 2 (.d8 0x4))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 67) (ForAllInputs (DataLoadPre (π.pc code 67) (fun s => AddrMode.addr (.base 2 (.d8 0x4)) s ((π.pc code 67) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 67) 0 (.base 2 (.d8 0x4))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 68) (addR64Imm8Effect (π.pc code 68) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (addR64Imm8Effect (π.pc code 68) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 69) (popR64Effect (π.pc code 69) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 60) (.out (π.pc code 69) (popR64Effect (π.pc code 69) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 69) (ForAllInputs (DataPopPre (π.pc code 69))) (popR64Effect (π.pc code 69) 1 3) (Reg.operands [.gpr 4] [])) #v[57]
    (.letOp (n := 62) (.out (π.pc code 70) (popR64Effect (π.pc code 70) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[60]
    (.letOp (n := 63) (.out (π.pc code 70) (popR64Effect (π.pc code 70) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[60]
    (.letOp (n := 64) (.exec (π.pc code 70) (ForAllInputs (DataPopPre (π.pc code 70))) (popR64Effect (π.pc code 70) 1 5) (Reg.operands [.gpr 4] [])) #v[60]
    (.letOp (n := 65) (.out (π.pc code 71) (popR64Effect (π.pc code 71) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[63]
    (.letOp (n := 66) (.out (π.pc code 71) (popR64Effect (π.pc code 71) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[63]
    (.letOp (n := 67) (.exec (π.pc code 71) (ForAllInputs (DataPopPre (π.pc code 71))) (popR64Effect (π.pc code 71) 2 12) (Reg.operands [.gpr 4] [])) #v[63]
    (.letOp (n := 68) (.out (π.pc code 72) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[66]
    (.letOp (n := 69) (.out (π.pc code 72) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 72) (ForAllInputs (DataRetPre (π.pc code 72))) (retEffect) (Reg.operands [.gpr 4] [])) #v[66]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 59), (4, 69), (5, 62), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 65), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71) (some ⟨68, by decide⟩))))))))))))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (addssXmmM32Effect (π.pc code 64) 4 0 (.base 2 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr, .gpr 2] []) (.reg (.mxcsr))) #v[23, 39, 2]
    (.letOp (n := 56) (.out (π.pc code 64) (addssXmmM32Effect (π.pc code 64) 4 0 (.base 2 .none)) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr, .gpr 2] []) (.reg (.xmm 0))) #v[23, 39, 2]
    (.letOp (n := 57) (.exec (π.pc code 64) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 64) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 64) + BitVec.ofNat 64 4)) 4))) (addssXmmM32Effect (π.pc code 64) 4 0 (.base 2 .none)) (Reg.operands [.xmm 0, .mxcsr, .gpr 2] [])) #v[23, 39, 2]
    (.letOp (n := 58) (.out (π.pc code 65) (comissXmmXmmEffect (π.pc code 65) 3 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[56, 25, 55]
    (.letOp (n := 59) (.out (π.pc code 65) (comissXmmXmmEffect (π.pc code 65) 3 0 2) (EffectPart.reads (.flag .CF) [.xmm 0, .xmm 2, .mxcsr] []) (.flag .CF)) #v[56, 25, 55]
    (.letOp (n := 60) (.out (π.pc code 65) (comissXmmXmmEffect (π.pc code 65) 3 0 2) (EffectPart.reads (.flag .ZF) [.xmm 0, .xmm 2, .mxcsr] []) (.flag .ZF)) #v[56, 25, 55]
    (.letOp (n := 61) (.exec (π.pc code 65) (FpMasked (fun s => s.RIP = (π.pc code 65))) (comissXmmXmmEffect (π.pc code 65) 3 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[56, 25, 55]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 60) (addR32Imm8Effect (π.pc code 60) 3 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (addR32Imm8Effect (π.pc code 60) 3 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 61) (addR64Imm8Effect (π.pc code 61) 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (addR64Imm8Effect (π.pc code 61) 2 0x8) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 62) (cmpR32R32Effect (π.pc code 62) 2 1 0) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 0] []) (.flag .ZF)) #v[55, 0]
    (.letOp (n := 60) (.out (π.pc code 62) (cmpR32R32Effect (π.pc code 62) 2 1 0) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 0] []) (.flag .SF)) #v[55, 0]
    (.letOp (n := 61) (.out (π.pc code 62) (cmpR32R32Effect (π.pc code 62) 2 1 0) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 0] []) (.flag .OF)) #v[55, 0]
    (.letOp (n := 62) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (cmpR32R32Effect (π.pc code 62) 2 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 63) (.pure (condOp 15)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 16, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 56) (movR64R64Effect (π.pc code 56) 2 3) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movR64R64Effect (π.pc code 56) 2 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 57) (xorR32R32Effect (π.pc code 57) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (xorR32R32Effect (π.pc code 57) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 58) (pxorXmmXmmEffect (π.pc code 58) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 60) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (pxorXmmXmmEffect (π.pc code 58) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 57), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (mulssXmmXmmEffect (π.pc code 53) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[25, 24, 39]
    (.letOp (n := 56) (.out (π.pc code 53) (mulssXmmXmmEffect (π.pc code 53) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[25, 24, 39]
    (.letOp (n := 57) (.exec (π.pc code 53) (FpMasked (fun s => s.RIP = (π.pc code 53))) (mulssXmmXmmEffect (π.pc code 53) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[25, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 54) (cmpR32Imm8Effect (π.pc code 54) 3 0 0xff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (cmpR32Imm8Effect (π.pc code 54) 3 0 0xff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 56), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 56), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (addssXmmM32Effect (π.pc code 50) 5 2 (.sib 3 (some 0) 3 .none)) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.mxcsr))) #v[25, 39, 3, 0]
    (.letOp (n := 56) (.out (π.pc code 50) (addssXmmM32Effect (π.pc code 50) 5 2 (.sib 3 (some 0) 3 .none)) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr, .gpr 3, .gpr 0] []) (.reg (.xmm 2))) #v[25, 39, 3, 0]
    (.letOp (n := 57) (.exec (π.pc code 50) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.sib 3 (some 0) 3 .none) s ((π.pc code 50) + BitVec.ofNat 64 5)) 4))) (addssXmmM32Effect (π.pc code 50) 5 2 (.sib 3 (some 0) 3 .none)) (Reg.operands [.xmm 2, .mxcsr, .gpr 3, .gpr 0] [])) #v[25, 39, 3, 0]
    (.letOp (n := 58) (.out (π.pc code 51) (comissXmmXmmEffect (π.pc code 51) 3 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[56, 23, 55]
    (.letOp (n := 59) (.out (π.pc code 51) (comissXmmXmmEffect (π.pc code 51) 3 2 0) (EffectPart.reads (.flag .CF) [.xmm 2, .xmm 0, .mxcsr] []) (.flag .CF)) #v[56, 23, 55]
    (.letOp (n := 60) (.out (π.pc code 51) (comissXmmXmmEffect (π.pc code 51) 3 2 0) (EffectPart.reads (.flag .ZF) [.xmm 2, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[56, 23, 55]
    (.letOp (n := 61) (.exec (π.pc code 51) (FpMasked (fun s => s.RIP = (π.pc code 51))) (comissXmmXmmEffect (π.pc code 51) 3 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[56, 23, 55]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 56), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 56), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (addR64Imm8Effect (π.pc code 47) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (addR64Imm8Effect (π.pc code 47) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 48) (cmpR64R64Effect (π.pc code 48) 12 0) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 0] []) (.flag .ZF)) #v[12, 55]
    (.letOp (n := 58) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (cmpR64R64Effect (π.pc code 48) 12 0) (Reg.operands [.gpr 12, .gpr 0] [])) #v[12, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 15, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 9, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (movssXmmM32Effect (π.pc code 43) 6 0 (.sib 4 none 0 (.d8 0xc))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 43) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 43) 6 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 44) (xorR32R32Effect (π.pc code 44) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (xorR32R32Effect (π.pc code 44) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 45) (pxorXmmXmmEffect (π.pc code 45) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 60) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (pxorXmmXmmEffect (π.pc code 45) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (testR32R32Effect (π.pc code 40) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (testR32R32Effect (π.pc code 40) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.out (π.pc code 41) (movssXmmM32Effect (π.pc code 41) 6 1 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 1)) [.gpr 4] []) (.reg (.xmm 1))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 41) + BitVec.ofNat 64 6)) 4)) (movssXmmM32Effect (π.pc code 41) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 59) ⟨.local 20, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movsxdR64R32Effect (π.pc code 32) 3 12 5) (EffectPart.reads (.reg (.gpr 12)) [.gpr 5] []) (.reg (.gpr 12))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movsxdR64R32Effect (π.pc code 32) 3 12 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 33) (movR32Imm32Effect (π.pc code 33) 5 1 0x401540) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR32Imm32Effect (π.pc code 33) 5 1 0x401540) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 34) (movR32Imm32Effect (π.pc code 34) 5 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32Imm32Effect (π.pc code 34) 5 2 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 35) (movR64R64Effect (π.pc code 35) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 62) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR64R64Effect (π.pc code 35) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 63) (.out (π.pc code 36) (movR64R64Effect (π.pc code 36) 6 12) (EffectPart.reads (.reg (.gpr 6)) [.gpr 12] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movR64R64Effect (π.pc code 36) 6 12) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 65) (.exec (π.pc code 37) (ForAllInputs (DataStorePre (π.pc code 37) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 37) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 37) 6 1 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[24, 4]
    (.letOp (n := 66) (.exec (π.pc code 38) (ForAllInputs (DataStorePre (π.pc code 38) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xc)) s ((π.pc code 38) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 38) 6 0 (.sib 4 none 0 (.d8 0xc))) (Reg.operands [.xmm 0, .gpr 4] [])) #v[23, 4]
    (.letOp (n := 67) (.out (π.pc code 39) (callEffect (fun _ => (π.sym "qsort")) (π.pc code 40)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 68) (.exec (π.pc code 39) (ForAllInputs (DataPushPre (π.pc code 39))) (callEffect (fun _ => (π.sym "qsort")) (π.pc code 40)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 69) (.const ⟨64, π.pc code 40⟩) #v[]
    (.terminate (.call ⟨.fn "qsort", RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 67), (5, 5), (6, 63), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 69) }))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (addR64Imm8Effect (π.pc code 29) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (addR64Imm8Effect (π.pc code 29) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 30) (cmpR64R64Effect (π.pc code 30) 6 0) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 0] []) (.flag .ZF)) #v[6, 55]
    (.letOp (n := 58) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (cmpR64R64Effect (π.pc code 30) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 2, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (movsxdR64R32Effect (π.pc code 24) 3 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movsxdR64R32Effect (π.pc code 24) 3 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 25) (addR32Imm8Effect (π.pc code 25) 3 5 0x1) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5] []) (.reg (.gpr 5))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (addR32Imm8Effect (π.pc code 25) 3 5 0x1) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 26) (leaR64Effect (π.pc code 26) 2 (.sib 3 (some 2) 3 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3, .gpr 2] []) (.reg (.gpr 2))) #v[3, 55]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (leaR64Effect (π.pc code 26) 2 (.sib 3 (some 2) 3 .none)) (Reg.operands [.gpr 3, .gpr 2] [])) #v[3, 55]
    (.letOp (n := 61) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.base 2 (.d8 0x4)) s ((π.pc code 27) + BitVec.ofNat 64 3)) 4)) (movM32R32LowEffect (π.pc code 27) 0 (.base 2 (.d8 0x4))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 59]
    (.letOp (n := 62) (.exec (π.pc code 28) (ForAllInputs (DataStorePre (π.pc code 28) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 28) + BitVec.ofNat 64 4)) 4)) (movssM32XmmEffect (π.pc code 28) 4 2 (.base 2 .none)) (Reg.operands [.xmm 2, .gpr 2] [])) #v[25, 59]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 4), (5, 57), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (movssXmmM32Effect (π.pc code 21) 5 2 (.sib 1 (some 0) 2 .none)) (EffectPart.reads (.reg (.xmm 2)) [.gpr 1, .gpr 0] []) (.reg (.xmm 2))) #v[1, 0]
    (.letOp (n := 56) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.sib 1 (some 0) 2 .none) s ((π.pc code 21) + BitVec.ofNat 64 5)) 4)) (movssXmmM32Effect (π.pc code 21) 5 2 (.sib 1 (some 0) 2 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 0]
    (.letOp (n := 57) (.out (π.pc code 22) (comissXmmXmmEffect (π.pc code 22) 3 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[55, 26, 39]
    (.letOp (n := 58) (.out (π.pc code 22) (comissXmmXmmEffect (π.pc code 22) 3 2 3) (EffectPart.reads (.flag .CF) [.xmm 2, .xmm 3, .mxcsr] []) (.flag .CF)) #v[55, 26, 39]
    (.letOp (n := 59) (.exec (π.pc code 22) (FpMasked (fun s => s.RIP = (π.pc code 22))) (comissXmmXmmEffect (π.pc code 22) 3 2 3) (Reg.operands [.xmm 2, .xmm 3, .mxcsr] [])) #v[55, 26, 39]
    (.letOp (n := 60) (.pure (condOp 2)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 14) (movsxdR64R32Effect (π.pc code 14) 3 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movsxdR64R32Effect (π.pc code 14) 3 6 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 15) (xorR32R32Effect (π.pc code 15) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (xorR32R32Effect (π.pc code 15) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 16) (xorR32R32Effect (π.pc code 16) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (xorR32R32Effect (π.pc code 16) 2 5 5) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (fun _ => nopEffect (π.pc code 17) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 64) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (fun _ => nopEffect (π.pc code 18) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (fun _ => nopEffect (π.pc code 19) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (fun _ => nopEffect (π.pc code 20) 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 59), (1, 55), (3, 3), (4, 4), (5, 61), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (leaR32Effect (π.pc code 1) 3 0 (.base 6 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (leaR32Effect (π.pc code 1) 3 0 (.base 6 (.d8 0xff))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (pxorXmmXmmEffect (π.pc code 2) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (pxorXmmXmmEffect (π.pc code 2) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[55, 5]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 63) (.out (π.pc code 4) (cvtsi2ssXmmR32Effect (π.pc code 4) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .gpr 0, .mxcsr] []) (.reg (.mxcsr))) #v[59, 57, 39]
    (.letOp (n := 64) (.out (π.pc code 4) (cvtsi2ssXmmR32Effect (π.pc code 4) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .gpr 0, .mxcsr] []) (.reg (.xmm 2))) #v[59, 57, 39]
    (.letOp (n := 65) (.exec (π.pc code 4) (FpMasked (fun s => s.RIP = (π.pc code 4))) (cvtsi2ssXmmR32Effect (π.pc code 4) 4 2 0) (Reg.operands [.xmm 2, .gpr 0, .mxcsr] [])) #v[59, 57, 39]
    (.letOp (n := 66) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[61, 3]
    (.letOp (n := 67) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[61, 3]
    (.letOp (n := 68) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 69) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 70) (.out (π.pc code 7) (subR64Imm8Effect (π.pc code 7) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[66]
    (.letOp (n := 71) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64Imm8Effect (π.pc code 7) 4 0x10) (Reg.operands [.gpr 4] [])) #v[66]
    (.letOp (n := 72) (.out (π.pc code 8) (movssXmmM32Effect (π.pc code 8) 8 3 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 3)) [] []) (.reg (.xmm 3))) #v[]
    (.letOp (n := 73) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 8) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 8) 8 3 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 74) (.out (π.pc code 9) (subssXmmXmmEffect (π.pc code 9) 4 3 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[72, 23, 63]
    (.letOp (n := 75) (.out (π.pc code 9) (subssXmmXmmEffect (π.pc code 9) 4 3 0) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 0, .mxcsr] []) (.reg (.xmm 3))) #v[72, 23, 63]
    (.letOp (n := 76) (.exec (π.pc code 9) (FpMasked (fun s => s.RIP = (π.pc code 9))) (subssXmmXmmEffect (π.pc code 9) 4 3 0) (Reg.operands [.xmm 3, .xmm 0, .mxcsr] [])) #v[72, 23, 63]
    (.letOp (n := 77) (.out (π.pc code 10) (divssXmmXmmEffect (π.pc code 10) 4 3 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[75, 64, 74]
    (.letOp (n := 78) (.out (π.pc code 10) (divssXmmXmmEffect (π.pc code 10) 4 3 2) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 2, .mxcsr] []) (.reg (.xmm 3))) #v[75, 64, 74]
    (.letOp (n := 79) (.exec (π.pc code 10) (FpMasked (fun s => s.RIP = (π.pc code 10))) (divssXmmXmmEffect (π.pc code 10) 4 3 2) (Reg.operands [.xmm 3, .xmm 2, .mxcsr] [])) #v[75, 64, 74]
    (.letOp (n := 80) (.out (π.pc code 11) (testR32R32Effect (π.pc code 11) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 81) (.out (π.pc code 11) (testR32R32Effect (π.pc code 11) 2 6 6) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 6] []) (.flag .SF)) #v[6, 6]
    (.letOp (n := 82) (.out (π.pc code 11) (testR32R32Effect (π.pc code 11) 2 6 6) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 6] []) (.flag .OF)) #v[6, 6]
    (.letOp (n := 83) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (testR32R32Effect (π.pc code 11) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 84) (.pure (condOp 14)) #v[80, 81, 82]
    (.terminate (.condBr (Fin.last 84) ⟨.local 18, RegMap.args [(0, 57), (2, 2), (3, 68), (4, 70), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 80), (20, 81), (21, 82), (22, 22), (23, 23), (24, 24), (25, 64), (26, 78), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 77), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩ ⟨.local 1, RegMap.args [(0, 57), (2, 2), (3, 68), (4, 70), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 80), (20, 81), (21, 82), (22, 22), (23, 23), (24, 24), (25, 64), (26, 78), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 77), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) .nil .nil) .nil) (.node (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) .nil .nil) .nil) (.node (b12 π) (.node (b20 π) .nil .nil) .nil)) (.node (b6 π)
    (.node (b10 π) (.node (b18 π) .nil .nil) .nil) (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"sample_topp", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x404ae0 : Nat := 0
noncomputable abbrev block_0x404b0e : Nat := 1
noncomputable abbrev block_0x404b40 : Nat := 2
noncomputable abbrev block_0x404b4a : Nat := 3
noncomputable abbrev block_0x404b5b : Nat := 4
noncomputable abbrev block_0x404b64 : Nat := 5
noncomputable abbrev block_0x404b88 : Nat := 6
noncomputable abbrev block_0x404b96 : Nat := 7
noncomputable abbrev block_0x404bc0 : Nat := 8
noncomputable abbrev block_0x404bc9 : Nat := 9
noncomputable abbrev block_0x404bd3 : Nat := 10
noncomputable abbrev block_0x404be0 : Nat := 11
noncomputable abbrev block_0x404c00 : Nat := 12
noncomputable abbrev block_0x404c0b : Nat := 13
noncomputable abbrev block_0x404c14 : Nat := 14
noncomputable abbrev block_0x404c20 : Nat := 15
noncomputable abbrev block_0x404c30 : Nat := 16
noncomputable abbrev block_0x404c36 : Nat := 17
noncomputable abbrev block_0x404c48 : Nat := 18
noncomputable abbrev block_0x404c5c : Nat := 19
noncomputable abbrev block_0x404c65 : Nat := 20

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 21 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 21 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.sample_topp
