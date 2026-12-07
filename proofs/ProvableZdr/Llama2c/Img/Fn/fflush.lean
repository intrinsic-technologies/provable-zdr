/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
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

namespace ProvableZdr.Llama2c.Img.Fn.fflush

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x55, 0x53, 0x48, 0x85, 0xFF, 0x74, 0x72, 0x8B, 0x87, 0x8C, 0x00, 0x00, 0x00, 0x48,
    0x89, 0xFB, 0x31, 0xED, 0x85, 0xC0, 0x0F, 0x89, 0xFE, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x43, 0x38,
    0x48, 0x39, 0x43, 0x28, 0x74, 0x15, 0x31, 0xD2, 0x31, 0xF6, 0x48, 0x89, 0xDF, 0xFF, 0x53, 0x48,
    0x48, 0x83, 0x7B, 0x28, 0x00, 0x0F, 0x84, 0xEB, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x73, 0x08, 0x48,
    0x8B, 0x43, 0x10, 0x48, 0x39, 0xC6, 0x74, 0x0E, 0x48, 0x29, 0xC6, 0xBA, 0x01, 0x00, 0x00, 0x00,
    0x48, 0x89, 0xDF, 0xFF, 0x53, 0x50, 0x66, 0x0F, 0xEF, 0xC0, 0x48, 0xC7, 0x43, 0x38, 0x00, 0x00,
    0x00, 0x00, 0x0F, 0x11, 0x43, 0x20, 0x0F, 0x11, 0x43, 0x08, 0x85, 0xED, 0x0F, 0x85, 0xCC, 0x00,
    0x00, 0x00, 0x31, 0xED, 0x89, 0xE8, 0x5B, 0x5D, 0x41, 0x5C, 0xC3, 0x48, 0x8B, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x31, 0xED, 0x48, 0x85, 0xC0, 0x74, 0x0E, 0x48, 0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0x89, 0xC5, 0x48, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85,
    0xC0, 0x74, 0x0E, 0x48, 0x8B, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x09,
    0xC5, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x18, 0xEB, 0x30, 0x48, 0x89, 0xDF, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x41, 0x89, 0xC4, 0x48, 0x8B, 0x43, 0x38, 0x48, 0x39, 0x43, 0x28, 0x74, 0x0A,
    0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x09, 0xC5, 0x45, 0x85, 0xE4, 0x74, 0x08, 0x48,
    0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x5B, 0x70, 0x48, 0x85, 0xDB, 0x74, 0x20,
    0x8B, 0x83, 0x8C, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x79, 0xC1, 0x48, 0x8B, 0x43, 0x38, 0x48, 0x39,
    0x43, 0x28, 0x74, 0xE3, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x09, 0xC5, 0xEB, 0xD7,
    0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x5A, 0xFF, 0xFF, 0xFF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x89,
    0xC5, 0xE9, 0xF6, 0xFE, 0xFF, 0xFF, 0x85, 0xED, 0x75, 0x0A, 0xBD, 0xFF, 0xFF, 0xFF, 0xFF, 0xE9,
    0x40, 0xFF, 0xFF, 0xFF, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xEC, 0x48, 0x89,
    0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x27, 0xFF, 0xFF, 0xFF]
  instrs := [(0x0, 2), (0x2, 1), (0x3, 1), (0x4, 3), (0x7, 2), (0x9, 6), (0xf, 3), (0x12, 2),
    (0x14, 2), (0x16, 6), (0x1c, 4), (0x20, 4), (0x24, 2), (0x26, 2), (0x28, 2), (0x2a, 3),
    (0x2d, 3), (0x30, 5), (0x35, 6), (0x3b, 4), (0x3f, 4), (0x43, 3), (0x46, 2), (0x48, 3),
    (0x4b, 5), (0x50, 3), (0x53, 3), (0x56, 4), (0x5a, 8), (0x62, 4), (0x66, 4), (0x6a, 2),
    (0x6c, 6), (0x72, 2), (0x74, 2), (0x76, 1), (0x77, 1), (0x78, 2), (0x7a, 1), (0x7b, 7),
    (0x82, 2), (0x84, 3), (0x87, 2), (0x89, 7), (0x90, 5), (0x95, 2), (0x97, 7), (0x9e, 3),
    (0xa1, 2), (0xa3, 7), (0xaa, 5), (0xaf, 2), (0xb1, 5), (0xb6, 3), (0xb9, 2), (0xbb, 3),
    (0xbe, 5), (0xc3, 3), (0xc6, 4), (0xca, 4), (0xce, 2), (0xd0, 3), (0xd3, 5), (0xd8, 2),
    (0xda, 3), (0xdd, 2), (0xdf, 3), (0xe2, 5), (0xe7, 4), (0xeb, 3), (0xee, 2), (0xf0, 6),
    (0xf6, 2), (0xf8, 2), (0xfa, 4), (0xfe, 4), (0x102, 2), (0x104, 3), (0x107, 5), (0x10c, 2),
    (0x10e, 2), (0x110, 5), (0x115, 5), (0x11a, 5), (0x11f, 2), (0x121, 5), (0x126, 2), (0x128, 2),
    (0x12a, 5), (0x12f, 5), (0x134, 3), (0x137, 5), (0x13c, 2), (0x13e, 3), (0x141, 5), (0x146, 5)]
  relocs := [⟨0x7e, .pc32, "__stdout_used", (-4)⟩, ⟨0x8c, .pc32, "__stdout_used", (-4)⟩,
    ⟨0x91, .plt32, "fflush", (-4)⟩, ⟨0x9a, .pc32, "__stderr_used", (-4)⟩,
    ⟨0xa6, .pc32, "__stderr_used", (-4)⟩, ⟨0xab, .plt32, "fflush", (-4)⟩,
    ⟨0xb2, .plt32, "__ofl_lock", (-4)⟩, ⟨0xbf, .plt32, "__lockfile", (-4)⟩,
    ⟨0xd4, .plt32, "fflush", (-4)⟩, ⟨0xe3, .plt32, "__unlockfile", (-4)⟩,
    ⟨0x108, .plt32, "fflush", (-4)⟩, ⟨0x111, .plt32, "__ofl_unlock", (-4)⟩,
    ⟨0x11b, .plt32, "__lockfile", (-4)⟩, ⟨0x138, .plt32, "__unlockfile", (-4)⟩,
    ⟨0x142, .plt32, "__unlockfile", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x4 (.node 0x12 (.node 0x2a (.node 0x6a
    (.node 0xd8 .nil .nil) (.node 0x146 .nil .nil)) (.node 0x9e (.node 0x10c .nil .nil) .nil))
    (.node 0x48 (.node 0x7b (.node 0xf0 .nil .nil) .nil) (.node 0xbb
    (.node 0x128 .nil .nil) .nil))) (.node 0x20 (.node 0x3b (.node 0x76
    (.node 0xe2 .nil .nil) .nil) (.node 0xaf (.node 0x11a .nil .nil) .nil)) (.node 0x56
    (.node 0x89 (.node 0xfe .nil .nil) .nil) (.node 0xca (.node 0x137 .nil .nil) .nil))))
    (.node 0x9 (.node 0x16 (.node 0x30 (.node 0x72 (.node 0xdd .nil .nil) .nil) (.node 0xa3
    (.node 0x110 .nil .nil) .nil)) (.node 0x50 (.node 0x84 (.node 0xf8 .nil .nil) .nil)
    (.node 0xc3 (.node 0x12f .nil .nil) .nil))) (.node 0x26 (.node 0x43 (.node 0x78
    (.node 0xeb .nil .nil) .nil) (.node 0xb6 (.node 0x121 .nil .nil) .nil)) (.node 0x62
    (.node 0x95 (.node 0x104 .nil .nil) .nil) (.node 0xd0 (.node 0x13e .nil .nil) .nil)))))
    (.node 0x3 (.node 0x7 (.node 0x14 (.node 0x2d (.node 0x6c (.node 0xda .nil .nil) .nil)
    (.node 0xa1 (.node 0x10e .nil .nil) .nil)) (.node 0x4b (.node 0x82
    (.node 0xf6 .nil .nil) .nil) (.node 0xbe (.node 0x12a .nil .nil) .nil))) (.node 0x24
    (.node 0x3f (.node 0x77 (.node 0xe7 .nil .nil) .nil) (.node 0xb1
    (.node 0x11f .nil .nil) .nil)) (.node 0x5a (.node 0x90 (.node 0x102 .nil .nil) .nil)
    (.node 0xce (.node 0x13c .nil .nil) .nil)))) (.node 0xf (.node 0x1c (.node 0x35 (.node 0x74
    (.node 0xdf .nil .nil) .nil) (.node 0xaa (.node 0x115 .nil .nil) .nil)) (.node 0x53
    (.node 0x87 (.node 0xfa .nil .nil) .nil) (.node 0xc6 (.node 0x134 .nil .nil) .nil)))
    (.node 0x28 (.node 0x46 (.node 0x7a (.node 0xee .nil .nil) .nil) (.node 0xb9
    (.node 0x126 .nil .nil) .nil)) (.node 0x66 (.node 0x97 (.node 0x107 .nil .nil) .nil)
    (.node 0xd3 (.node 0x141 .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0x5 (.node 0xd (.node 0x1b (.node 0x33 (.node 0x52 .nil .nil) .nil)
    (.node 0x42 (.node 0x5f .nil .nil) .nil)) (.node 0x2b (.node 0x39 (.node 0x58 .nil .nil) .nil)
    (.node 0x4a .nil .nil))) (.node 0x13 (.node 0x22 (.node 0x35 (.node 0x54 .nil .nil) .nil)
    (.node 0x45 .nil .nil)) (.node 0x2e (.node 0x3f (.node 0x5c .nil .nil) .nil)
    (.node 0x4f .nil .nil)))) (.node 0xa (.node 0x11 (.node 0x21 (.node 0x34
    (.node 0x53 .nil .nil) .nil) (.node 0x44 .nil .nil)) (.node 0x2d (.node 0x3d
    (.node 0x5a .nil .nil) .nil) (.node 0x4d .nil .nil))) (.node 0x17 (.node 0x27 (.node 0x37
    (.node 0x56 .nil .nil) .nil) (.node 0x47 .nil .nil)) (.node 0x31 (.node 0x40
    (.node 0x5d .nil .nil) .nil) (.node 0x51 .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 1] (.node [2, 2, 2, 4] (.node [2, 1, 1, 1, 2, 1]
    (.node [2] (.node [0] .nil .nil) .nil) (.node [2, 3] (.node [0] .nil .nil) .nil))
    (.node [2, 3] (.node [2, 2, 2, 1] (.node [2, 0] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil)))
    (.node [2, 2, 2, 1] (.node [2, 3, 3, 3, 3] (.node [2, 0] (.node [2, 0] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 2, 1] (.node [2] (.node [0] .nil .nil) .nil)
    (.node [2, 0] .nil .nil)))) (.node [2, 2, 1] (.node [2, 1] (.node [2] (.node [3]
    (.node [3] .nil .nil) .nil) (.node [2] .nil .nil)) (.node [2] (.node [2, 3]
    (.node [2, 3] .nil .nil) .nil) (.node [2, 3] .nil .nil))) (.node [2, 2, 2, 4]
    (.node [2, 2, 2, 1] (.node [2, 3] (.node [2, 1] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil))
    (.node [2, 3] (.node [2, 1] (.node [2, 3] .nil .nil) .nil) (.node [3] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffd6 (.node 0x6dff81ffc0ff3b (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0eff6 .nil .nil) .nil) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0efd6 .nil .nil) .nil)) (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0efff
    (.node 0x6dff81ffc0efd6 .nil .nil) .nil) (.node 0x6dff81ffc0fffe .nil .nil)))
    (.node 0x6dff81ffc0ffbe (.node 0x6dff81ffc0eff6 (.node 0x6dff81ffc0fff7
    (.node 0x6dff81ffc0ff9f .nil .nil) .nil) (.node 0x6dff81ffc0ffff .nil .nil))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0efd6 .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)))) (.node 0x6dff81ffc0ffbe (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0efd6 (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0ffdf (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc0ff7f .nil .nil)))
    (.node 0x6c00807fc0f37b (.node 0x6dff81ffc0ffde (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0fffe .nil .nil))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7f .nil .nil) .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b39 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 8, RegMap.args (entryMap (live 39)) 55⟩)

@[cfg_block] noncomputable def b38 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 93) (movR64R64Effect (π.pc code 93) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (movR64R64Effect (π.pc code 93) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 94) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 95)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 94) (ForAllInputs (DataPushPre (π.pc code 94))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 95)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 95⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 39, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b37 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 35, RegMap.args (entryMap (live 37)) 55⟩)

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 90) (movR64R64Effect (π.pc code 90) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movR64R64Effect (π.pc code 90) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 91) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 92)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 91) (ForAllInputs (DataPushPre (π.pc code 91))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 92)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 92⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 37, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (movR32Imm32Effect (π.pc code 88) 5 5 0xffffffff) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (movR32Imm32Effect (π.pc code 88) 5 5 0xffffffff) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 9, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 86) (testR32R32Effect (π.pc code 86) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 56) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (testR32R32Effect (π.pc code 86) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 36, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (movR32R32Effect (π.pc code 84) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR32R32Effect (π.pc code 84) 2 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 83) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 84)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 83) (ForAllInputs (DataPushPre (π.pc code 83))) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 84)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 84⟩) #v[]
    (.terminate (.call ⟨.fn "__lockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 33, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b31 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 9, RegMap.args (entryMap (live 31)) 55⟩)

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (callEffect (fun _ => (π.sym "__ofl_unlock")) (π.pc code 82)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 81) (ForAllInputs (DataPushPre (π.pc code 81))) (callEffect (fun _ => (π.sym "__ofl_unlock")) (π.pc code 82)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 82⟩) #v[]
    (.terminate (.call ⟨.fn "__ofl_unlock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 31, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (orR32R32Effect (π.pc code 79) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (orR32R32Effect (π.pc code 79) 2 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (movR64R64Effect (π.pc code 77) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movR64R64Effect (π.pc code 77) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 78) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 79)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 78) (ForAllInputs (DataPushPre (π.pc code 78))) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 79)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 79⟩) #v[]
    (.terminate (.call ⟨.fn "fflush", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 29, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (movR64M64Effect (π.pc code 74) 0 (.base 3 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 74) (ForAllInputs (DataLoadPre (π.pc code 74) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 74) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 74) 0 (.base 3 (.d8 0x38))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 75) (cmpMREffect (π.pc code 75) 4 64 0 (.base 3 (.d8 0x28))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 75) + BitVec.ofNat 64 4)) 8)) (cmpMREffect (π.pc code 75) 4 64 0 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 24, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 28, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 71) (movR32M32LowEffect (π.pc code 71) 0 (.base 3 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 71) (ForAllInputs (DataLoadPre (π.pc code 71) (fun s => AddrMode.addr (.base 3 (.d32 0x8c)) s ((π.pc code 71) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 71) 0 (.base 3 (.d32 0x8c))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 72) (testR32R32Effect (π.pc code 72) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (testR32R32Effect (π.pc code 72) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 9)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 18, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 27, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (testR64R64Effect (π.pc code 69) 3 3) (EffectPart.reads (.flag .ZF) [.gpr 3, .gpr 3] []) (.flag .ZF)) #v[3, 3]
    (.letOp (n := 56) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (testR64R64Effect (π.pc code 69) 3 3) (Reg.operands [.gpr 3, .gpr 3] [])) #v[3, 3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (movR64M64Effect (π.pc code 68) 3 (.base 3 (.d8 0x70))) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.base 3 (.d8 0x70)) s ((π.pc code 68) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 68) 3 (.base 3 (.d8 0x70))) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (movR64R64Effect (π.pc code 66) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (movR64R64Effect (π.pc code 66) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 67) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 68)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 67) (ForAllInputs (DataPushPre (π.pc code 67))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 68)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 68⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 24, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (testR32R32Effect (π.pc code 64) 3 12 12) (EffectPart.reads (.flag .ZF) [.gpr 12, .gpr 12] []) (.flag .ZF)) #v[12, 12]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (testR32R32Effect (π.pc code 64) 3 12 12) (Reg.operands [.gpr 12, .gpr 12] [])) #v[12, 12]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 63) (orR32R32Effect (π.pc code 63) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (orR32R32Effect (π.pc code 63) 2 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.terminate (.br ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (movR64R64Effect (π.pc code 61) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (movR64R64Effect (π.pc code 61) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 62) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 63)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 62) (ForAllInputs (DataPushPre (π.pc code 62))) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 63)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 63⟩) #v[]
    (.terminate (.call ⟨.fn "fflush", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 21, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (movR32R32Effect (π.pc code 57) 3 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movR32R32Effect (π.pc code 57) 3 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 58) (movR64M64Effect (π.pc code 58) 0 (.base 3 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 58) (ForAllInputs (DataLoadPre (π.pc code 58) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 58) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 58) 0 (.base 3 (.d8 0x38))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 59) (cmpMREffect (π.pc code 59) 4 64 0 (.base 3 (.d8 0x28))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[57, 3]
    (.letOp (n := 60) (.exec (π.pc code 59) (ForAllInputs (DataLoadPre (π.pc code 59) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 59) + BitVec.ofNat 64 4)) 8)) (cmpMREffect (π.pc code 59) 4 64 0 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 22, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 20, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movR64R64Effect (π.pc code 55) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR64R64Effect (π.pc code 55) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 56) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 57)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 56) (ForAllInputs (DataPushPre (π.pc code 56))) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 57)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 57⟩) #v[]
    (.terminate (.call ⟨.fn "__lockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (movR64M64Effect (π.pc code 53) 3 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 53) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 53) 3 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (callEffect (fun _ => (π.sym "__ofl_lock")) (π.pc code 53)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 52) (ForAllInputs (DataPushPre (π.pc code 52))) (callEffect (fun _ => (π.sym "__ofl_lock")) (π.pc code 53)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 53⟩) #v[]
    (.terminate (.call ⟨.fn "__ofl_lock", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (orR32R32Effect (π.pc code 51) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 0] []) (.reg (.gpr 5))) #v[5, 0]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (orR32R32Effect (π.pc code 51) 2 5 0) (Reg.operands [.gpr 5, .gpr 0] [])) #v[5, 0]
    (.terminate (.br ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (movR64M64Effect (π.pc code 49) 7 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 49) (ForAllInputs (DataLoadPre (π.pc code 49) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 49) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 49) 7 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 50) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 51)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 50) (ForAllInputs (DataPushPre (π.pc code 50))) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 51)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 51⟩) #v[]
    (.terminate (.call ⟨.fn "fflush", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 15, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (movR64M64Effect (π.pc code 46) 0 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 46) (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 46) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 46) 0 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 47) (testR64R64Effect (π.pc code 47) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (testR64R64Effect (π.pc code 47) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 16, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movR32R32Effect (π.pc code 45) 2 5 0) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR32R32Effect (π.pc code 45) 2 5 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (movR64M64Effect (π.pc code 43) 7 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 43) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 43) 7 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 44) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 45)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 44) (ForAllInputs (DataPushPre (π.pc code 44))) (callEffect (fun _ => (π.sym "fflush")) (π.pc code 45)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 45⟩) #v[]
    (.terminate (.call ⟨.fn "fflush", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64M64Effect (π.pc code 39) 0 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 39) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 39) 0 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 40) (xorR32R32Effect (π.pc code 40) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (xorR32R32Effect (π.pc code 40) 2 5 5) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 41) (testR64R64Effect (π.pc code 41) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 60) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (testR64R64Effect (π.pc code 41) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 13, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movR32R32Effect (π.pc code 34) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32R32Effect (π.pc code 34) 2 0 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.out (π.pc code 35) (popR64Effect (π.pc code 35) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 35) (ForAllInputs (DataPopPre (π.pc code 35))) (popR64Effect (π.pc code 35) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 36) (popR64Effect (π.pc code 36) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 36) (ForAllInputs (DataPopPre (π.pc code 36))) (popR64Effect (π.pc code 36) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 37) (ForAllInputs (DataPopPre (π.pc code 37))) (popR64Effect (π.pc code 37) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 38) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[64]
    (.letOp (n := 67) (.out (π.pc code 38) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 38) (ForAllInputs (DataRetPre (π.pc code 38))) (retEffect) (Reg.operands [.gpr 4] [])) #v[64]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 67), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69) (some ⟨66, by decide⟩))))))))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (xorR32R32Effect (π.pc code 33) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (xorR32R32Effect (π.pc code 33) 2 5 5) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 9, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 55), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (pxorXmmXmmEffect (π.pc code 27) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (pxorXmmXmmEffect (π.pc code 27) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.exec (π.pc code 28) (ForAllInputs (DataStorePre (π.pc code 28) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 28) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 28) (.base 3 (.d8 0x38)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.base 3 (.d8 0x20)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 29) 4 0 (.base 3 (.d8 0x20))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.exec (π.pc code 30) (ForAllInputs (DataStorePre (π.pc code 30) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 30) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 30) 4 0 (.base 3 (.d8 0x8))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 60) (.out (π.pc code 31) (testR32R32Effect (π.pc code 31) 2 5 5) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 5] []) (.flag .ZF)) #v[5, 5]
    (.letOp (n := 61) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (testR32R32Effect (π.pc code 31) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 62) (.pure (condOp 5)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 38, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (subR64R64Effect (π.pc code 23) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 0] []) (.reg (.gpr 6))) #v[6, 0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (subR64R64Effect (π.pc code 23) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 0]
    (.letOp (n := 57) (.out (π.pc code 24) (movR32Imm32Effect (π.pc code 24) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR32Imm32Effect (π.pc code 24) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 25) (movR64R64Effect (π.pc code 25) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR64R64Effect (π.pc code 25) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 26) (callEffect (callMemPtr (π.pc code 26) (.base 3 (.d8 0x50))) ((π.pc code 26) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x50))))) (EffectPart.reads (.target) [.gpr 4, .gpr 3] []) (.target)) #v[4, 3]
    (.letOp (n := 62) (.out (π.pc code 26) (callEffect (callMemPtr (π.pc code 26) (.base 3 (.d8 0x50))) ((π.pc code 26) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x50))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 63) (.exec (π.pc code 26) (ForAllInputs (DataCallMemPre (π.pc code 26) (.base 3 (.d8 0x50)))) (callEffect (callMemPtr (π.pc code 26) (.base 3 (.d8 0x50))) ((π.pc code 26) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x50))))) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 64) (.const ⟨64, π.pc code 27⟩) #v[]
    (.terminate (.switchCall ⟨61, by decide⟩ (VM.functionEdges π ["__stdio_seek"] (RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 62), (5, 5), (6, 55), (7, 59), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65)) { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR64M64Effect (π.pc code 19) 6 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 19) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 19) 6 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 20) (movR64M64Effect (π.pc code 20) 0 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 20) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 20) 0 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 21) (cmpR64R64Effect (π.pc code 21) 6 0) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 0] []) (.flag .ZF)) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (cmpR64R64Effect (π.pc code 21) 6 0) (Reg.operands [.gpr 6, .gpr 0] [])) #v[55, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 7, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 6, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (cmpMImm8Effect (π.pc code 17) 5 64 (.base 3 (.d8 0x28)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 17) (ForAllInputs (DataLoadPre (π.pc code 17) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 17) + BitVec.ofNat 64 5)) 8)) (cmpMImm8Effect (π.pc code 17) 5 64 (.base 3 (.d8 0x28)) 0x0) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (xorR32R32Effect (π.pc code 13) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (xorR32R32Effect (π.pc code 13) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 14) (xorR32R32Effect (π.pc code 14) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (xorR32R32Effect (π.pc code 14) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 16) (callEffect (callMemPtr (π.pc code 16) (.base 3 (.d8 0x48))) ((π.pc code 16) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (EffectPart.reads (.target) [.gpr 4, .gpr 3] []) (.target)) #v[4, 3]
    (.letOp (n := 62) (.out (π.pc code 16) (callEffect (callMemPtr (π.pc code 16) (.base 3 (.d8 0x48))) ((π.pc code 16) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 63) (.exec (π.pc code 16) (ForAllInputs (DataCallMemPre (π.pc code 16) (.base 3 (.d8 0x48)))) (callEffect (callMemPtr (π.pc code 16) (.base 3 (.d8 0x48))) ((π.pc code 16) + BitVec.ofNat 64 (callMemLen (.base 3 (.d8 0x48))))) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 64) (.const ⟨64, π.pc code 17⟩) #v[]
    (.terminate (.switchCall ⟨61, by decide⟩ (VM.functionEdges π ["__stdio_write", "__stdout_write", "sn_write"] (RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 62), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65)) { target := .local 4, kept := #v[], arity := rfl, guard := some (Fin.last 64) })))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (movR64M64Effect (π.pc code 10) 0 (.base 3 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 3 (.d8 0x38)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 10) 0 (.base 3 (.d8 0x38))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 11) (cmpMREffect (π.pc code 11) 4 64 0 (.base 3 (.d8 0x28))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.base 3 (.d8 0x28)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 8)) (cmpMREffect (π.pc code 11) 4 64 0 (.base 3 (.d8 0x28))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (movR32M32LowEffect (π.pc code 5) 0 (.base 7 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.base 7 (.d32 0x8c)) s ((π.pc code 5) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 5) 0 (.base 7 (.d32 0x8c))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 7) (xorR32R32Effect (π.pc code 7) 2 5 5) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (xorR32R32Effect (π.pc code 7) 2 5 5) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 8) (testR32R32Effect (π.pc code 8) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 62) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (testR32R32Effect (π.pc code 8) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 63) (.pure (condOp 9)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 32, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 2, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 4), (5, 59), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[55, 5]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[57, 3]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 61) (.out (π.pc code 3) (testR64R64Effect (π.pc code 3) 7 7) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 7] []) (.flag .ZF)) #v[7, 7]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (testR64R64Effect (π.pc code 3) 7 7) (Reg.operands [.gpr 7, .gpr 7] [])) #v[7, 7]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 10, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) (.node (b39 π) .nil .nil) .nil)) (.node (b11 π) (.node
    (b19 π) (.node (b35 π) .nil .nil) .nil) (.node (b27 π) .nil .nil))) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π) .nil .nil)) (.node
    (b13 π) (.node (b21 π) (.node (b37 π) .nil .nil) .nil) (.node (b29 π) .nil .nil)))) (.node
    (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node (b32 π) .nil .nil) .nil) (.node
    (b24 π) .nil .nil)) (.node (b12 π) (.node (b20 π) (.node (b36 π) .nil .nil) .nil) (.node
    (b28 π) .nil .nil))) (.node (b6 π) (.node (b10 π) (.node (b18 π) (.node
    (b34 π) .nil .nil) .nil) (.node (b26 π) .nil .nil)) (.node (b14 π) (.node (b22 π) (.node
    (b38 π) .nil .nil) .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"fflush", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4084e0 : Nat := 0
noncomputable abbrev block_0x4084e9 : Nat := 1
noncomputable abbrev block_0x4084fc : Nat := 2
noncomputable abbrev block_0x408506 : Nat := 3
noncomputable abbrev block_0x408510 : Nat := 4
noncomputable abbrev block_0x40851b : Nat := 5
noncomputable abbrev block_0x408528 : Nat := 6
noncomputable abbrev block_0x408536 : Nat := 7
noncomputable abbrev block_0x408552 : Nat := 8
noncomputable abbrev block_0x408554 : Nat := 9
noncomputable abbrev block_0x40855b : Nat := 10
noncomputable abbrev block_0x408569 : Nat := 11
noncomputable abbrev block_0x408575 : Nat := 12
noncomputable abbrev block_0x408577 : Nat := 13
noncomputable abbrev block_0x408583 : Nat := 14
noncomputable abbrev block_0x40858f : Nat := 15
noncomputable abbrev block_0x408591 : Nat := 16
noncomputable abbrev block_0x408596 : Nat := 17
noncomputable abbrev block_0x40859b : Nat := 18
noncomputable abbrev block_0x4085a3 : Nat := 19
noncomputable abbrev block_0x4085b0 : Nat := 20
noncomputable abbrev block_0x4085b8 : Nat := 21
noncomputable abbrev block_0x4085ba : Nat := 22
noncomputable abbrev block_0x4085bf : Nat := 23
noncomputable abbrev block_0x4085c7 : Nat := 24
noncomputable abbrev block_0x4085cb : Nat := 25
noncomputable abbrev block_0x4085d0 : Nat := 26
noncomputable abbrev block_0x4085da : Nat := 27
noncomputable abbrev block_0x4085e4 : Nat := 28
noncomputable abbrev block_0x4085ec : Nat := 29
noncomputable abbrev block_0x4085f0 : Nat := 30
noncomputable abbrev block_0x4085f5 : Nat := 31
noncomputable abbrev block_0x4085fa : Nat := 32
noncomputable abbrev block_0x4085ff : Nat := 33
noncomputable abbrev block_0x408606 : Nat := 34
noncomputable abbrev block_0x40860a : Nat := 35
noncomputable abbrev block_0x408614 : Nat := 36
noncomputable abbrev block_0x40861c : Nat := 37
noncomputable abbrev block_0x40861e : Nat := 38
noncomputable abbrev block_0x408626 : Nat := 39

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 40 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 40 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.fflush
