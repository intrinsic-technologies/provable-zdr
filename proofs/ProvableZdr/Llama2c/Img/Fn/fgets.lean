/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.fgets

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x89, 0xF7, 0x41, 0x56, 0x41, 0x55, 0x49, 0x89, 0xFD, 0x41, 0x54, 0x55, 0x53,
    0x48, 0x89, 0xD3, 0x48, 0x83, 0xEC, 0x18, 0x8B, 0x82, 0x8C, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x79,
    0x3E, 0x45, 0x31, 0xF6, 0x83, 0xFE, 0x01, 0x7E, 0x0C, 0x41, 0x83, 0xEF, 0x01, 0x4D, 0x89, 0xEC,
    0xE9, 0xB4, 0x00, 0x00, 0x00, 0x8B, 0x92, 0x88, 0x00, 0x00, 0x00, 0x8D, 0x42, 0xFF, 0x09, 0xD0,
    0x89, 0x83, 0x88, 0x00, 0x00, 0x00, 0x31, 0xC0, 0x41, 0x83, 0xFF, 0x01, 0x0F, 0x85, 0xEF, 0x00,
    0x00, 0x00, 0x41, 0xC6, 0x45, 0x00, 0x00, 0x4C, 0x89, 0xE8, 0xE9, 0xE2, 0x00, 0x00, 0x00, 0x48,
    0x89, 0xD7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x41, 0x89, 0xC6, 0x41, 0x83, 0xFF, 0x01, 0x7F, 0xB9,
    0x8B, 0x93, 0x88, 0x00, 0x00, 0x00, 0x8D, 0x42, 0xFF, 0x09, 0xD0, 0x89, 0x83, 0x88, 0x00, 0x00,
    0x00, 0x45, 0x85, 0xF6, 0x74, 0xC0, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xB6,
    0x48, 0x8B, 0x6B, 0x10, 0x4C, 0x89, 0xE7, 0x48, 0x29, 0xF5, 0x48, 0x39, 0xD5, 0x48, 0x0F, 0x47,
    0xEA, 0x48, 0x89, 0xEA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x43, 0x08, 0x49, 0x8D, 0x14,
    0x2C, 0x48, 0x01, 0xE8, 0x48, 0x89, 0x43, 0x08, 0x41, 0x29, 0xEF, 0x0F, 0x84, 0xB4, 0x00, 0x00,
    0x00, 0x48, 0x3B, 0x43, 0x10, 0x0F, 0x84, 0x85, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x48, 0x01, 0x48,
    0x89, 0x4B, 0x08, 0x0F, 0xB6, 0x00, 0x88, 0x02, 0x41, 0x83, 0xEF, 0x01, 0x4C, 0x8D, 0x62, 0x01,
    0x3C, 0x0A, 0x74, 0x4B, 0x45, 0x85, 0xFF, 0x74, 0x46, 0x48, 0x8B, 0x7B, 0x08, 0x48, 0x8B, 0x53,
    0x10, 0x48, 0x39, 0xD7, 0x74, 0x5D, 0x48, 0x29, 0xFA, 0xBE, 0x0A, 0x00, 0x00, 0x00, 0xE8, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x8B, 0x73, 0x08, 0x49, 0x63, 0xD7, 0x48, 0x85, 0xC0, 0x74, 0x81, 0x48,
    0x29, 0xF0, 0x4C, 0x89, 0xE7, 0x48, 0x8D, 0x68, 0x01, 0x48, 0x39, 0xD5, 0x48, 0x0F, 0x47, 0xEA,
    0x48, 0x89, 0xEA, 0x49, 0x01, 0xEC, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x01, 0x6B, 0x08, 0x4D,
    0x85, 0xED, 0x74, 0x05, 0x41, 0xC6, 0x04, 0x24, 0x00, 0x4C, 0x89, 0xE8, 0x45, 0x85, 0xF6, 0x75,
    0x39, 0x48, 0x83, 0xC4, 0x18, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D, 0x41, 0x5E, 0x41, 0x5F, 0xC3,
    0x49, 0x89, 0xD4, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x78, 0x08, 0x4C,
    0x89, 0xE2, 0xE9, 0x6F, 0xFF, 0xFF, 0xFF, 0x31, 0xC0, 0x4D, 0x39, 0xE5, 0x74, 0xCE, 0xF6, 0x03,
    0x10, 0x74, 0xC9, 0xEB, 0xBA, 0x49, 0x89, 0xD4, 0xEB, 0xB5, 0x48, 0x89, 0xDF, 0x48, 0x89, 0x44,
    0x24, 0x08, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x44, 0x24, 0x08, 0xEB, 0xB3]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 2), (0x7, 2), (0x9, 3), (0xc, 2), (0xe, 1), (0xf, 1),
    (0x10, 3), (0x13, 4), (0x17, 6), (0x1d, 2), (0x1f, 2), (0x21, 3), (0x24, 3), (0x27, 2),
    (0x29, 4), (0x2d, 3), (0x30, 5), (0x35, 6), (0x3b, 3), (0x3e, 2), (0x40, 6), (0x46, 2),
    (0x48, 4), (0x4c, 6), (0x52, 5), (0x57, 3), (0x5a, 5), (0x5f, 3), (0x62, 5), (0x67, 3),
    (0x6a, 4), (0x6e, 2), (0x70, 6), (0x76, 3), (0x79, 2), (0x7b, 6), (0x81, 3), (0x84, 2),
    (0x86, 3), (0x89, 5), (0x8e, 2), (0x90, 4), (0x94, 3), (0x97, 3), (0x9a, 3), (0x9d, 4),
    (0xa1, 3), (0xa4, 5), (0xa9, 4), (0xad, 4), (0xb1, 3), (0xb4, 4), (0xb8, 3), (0xbb, 6),
    (0xc1, 4), (0xc5, 6), (0xcb, 4), (0xcf, 4), (0xd3, 3), (0xd6, 2), (0xd8, 4), (0xdc, 4),
    (0xe0, 2), (0xe2, 2), (0xe4, 3), (0xe7, 2), (0xe9, 4), (0xed, 4), (0xf1, 3), (0xf4, 2),
    (0xf6, 3), (0xf9, 5), (0xfe, 5), (0x103, 4), (0x107, 3), (0x10a, 3), (0x10d, 2), (0x10f, 3),
    (0x112, 3), (0x115, 4), (0x119, 3), (0x11c, 4), (0x120, 3), (0x123, 3), (0x126, 5), (0x12b, 4),
    (0x12f, 3), (0x132, 2), (0x134, 5), (0x139, 3), (0x13c, 3), (0x13f, 2), (0x141, 4), (0x145, 1),
    (0x146, 1), (0x147, 2), (0x149, 2), (0x14b, 2), (0x14d, 2), (0x14f, 1), (0x150, 3), (0x153, 3),
    (0x156, 5), (0x15b, 2), (0x15d, 2), (0x15f, 3), (0x162, 5), (0x167, 2), (0x169, 3), (0x16c, 2),
    (0x16e, 3), (0x171, 2), (0x173, 2), (0x175, 3), (0x178, 2), (0x17a, 3), (0x17d, 5), (0x182, 5),
    (0x187, 5), (0x18c, 2)]
  relocs := [⟨0x63, .plt32, "__lockfile", (-4)⟩, ⟨0x8a, .plt32, "__unlockfile", (-4)⟩,
    ⟨0xa5, .plt32, "memcpy", (-4)⟩, ⟨0xff, .plt32, "memchr", (-4)⟩, ⟨0x127, .plt32, "memcpy", (-4)⟩,
    ⟨0x157, .plt32, "__uflow", (-4)⟩, ⟨0x183, .plt32, "__unlockfile", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x7 (.node 0xf (.node 0x27 (.node 0x67
    (.node 0xdc .nil .nil) (.node 0x145 .nil .nil)) (.node 0x9d (.node 0x10f .nil .nil)
    (.node 0x16c .nil .nil))) (.node 0x46 (.node 0x84 (.node 0xf4 .nil .nil)
    (.node 0x153 .nil .nil)) (.node 0xbb (.node 0x12b .nil .nil) (.node 0x182 .nil .nil))))
    (.node 0x1d (.node 0x35 (.node 0x76 (.node 0xe7 .nil .nil) (.node 0x14b .nil .nil))
    (.node 0xad (.node 0x11c .nil .nil) (.node 0x175 .nil .nil))) (.node 0x57 (.node 0x90
    (.node 0x103 .nil .nil) (.node 0x15f .nil .nil)) (.node 0xcf (.node 0x139 .nil .nil) .nil))))
    (.node 0xc (.node 0x13 (.node 0x2d (.node 0x6e (.node 0xe2 .nil .nil) (.node 0x147 .nil .nil))
    (.node 0xa4 (.node 0x115 .nil .nil) (.node 0x171 .nil .nil))) (.node 0x4c (.node 0x89
    (.node 0xf9 .nil .nil) (.node 0x15b .nil .nil)) (.node 0xc5 (.node 0x132 .nil .nil)
    (.node 0x18c .nil .nil)))) (.node 0x21 (.node 0x3e (.node 0x7b (.node 0xed .nil .nil)
    (.node 0x14f .nil .nil)) (.node 0xb4 (.node 0x123 .nil .nil) (.node 0x17a .nil .nil)))
    (.node 0x5f (.node 0x97 (.node 0x10a .nil .nil) (.node 0x167 .nil .nil)) (.node 0xd6
    (.node 0x13f .nil .nil) .nil))))) (.node 0x5 (.node 0x9 (.node 0x10 (.node 0x29 (.node 0x6a
    (.node 0xe0 .nil .nil) (.node 0x146 .nil .nil)) (.node 0xa1 (.node 0x112 .nil .nil)
    (.node 0x16e .nil .nil))) (.node 0x48 (.node 0x86 (.node 0xf6 .nil .nil)
    (.node 0x156 .nil .nil)) (.node 0xc1 (.node 0x12f .nil .nil) (.node 0x187 .nil .nil))))
    (.node 0x1f (.node 0x3b (.node 0x79 (.node 0xe9 .nil .nil) (.node 0x14d .nil .nil))
    (.node 0xb1 (.node 0x120 .nil .nil) (.node 0x178 .nil .nil))) (.node 0x5a (.node 0x94
    (.node 0x107 .nil .nil) (.node 0x162 .nil .nil)) (.node 0xd3 (.node 0x13c .nil .nil) .nil))))
    (.node 0xe (.node 0x17 (.node 0x30 (.node 0x70 (.node 0xe4 .nil .nil) (.node 0x149 .nil .nil))
    (.node 0xa9 (.node 0x119 .nil .nil) (.node 0x173 .nil .nil))) (.node 0x52 (.node 0x8e
    (.node 0xfe .nil .nil) (.node 0x15d .nil .nil)) (.node 0xcb (.node 0x134 .nil .nil) .nil)))
    (.node 0x24 (.node 0x40 (.node 0x81 (.node 0xf1 .nil .nil) (.node 0x150 .nil .nil))
    (.node 0xb8 (.node 0x126 .nil .nil) (.node 0x17d .nil .nil))) (.node 0x62 (.node 0x9a
    (.node 0x10d .nil .nil) (.node 0x169 .nil .nil)) (.node 0xd8 (.node 0x141 .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0xd (.node 0x13 (.node 0x1f (.node 0x3d (.node 0x6d .nil .nil) .nil)
    (.node 0x5a .nil .nil)) (.node 0x2b (.node 0x4b (.node 0x75 .nil .nil) .nil)
    (.node 0x66 .nil .nil))) (.node 0x1a (.node 0x28 (.node 0x44 (.node 0x72 .nil .nil) .nil)
    (.node 0x5c .nil .nil)) (.node 0x38 (.node 0x57 .nil .nil) (.node 0x69 .nil .nil))))
    (.node 0x10 (.node 0x17 (.node 0x22 (.node 0x42 (.node 0x70 .nil .nil) .nil)
    (.node 0x5b .nil .nil)) (.node 0x32 (.node 0x4f (.node 0x78 .nil .nil) .nil)
    (.node 0x67 .nil .nil))) (.node 0x1d (.node 0x2a (.node 0x48 (.node 0x73 .nil .nil) .nil)
    (.node 0x5e .nil .nil)) (.node 0x3a (.node 0x58 .nil .nil) (.node 0x6b .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 4, 1] (.node [2, 2, 2, 1]
    (.node [2, 4, 1] (.node [1, 2, 2, 2, 1] (.node [2, 2, 1] .nil .nil) .nil)
    (.node [1] .nil .nil)) (.node [2, 2, 2, 3, 2, 2, 3] (.node [2, 2, 2, 1]
    (.node [2, 1, 3] .nil .nil) .nil) (.node [2] .nil .nil))) (.node [1, 2, 0] (.node [2, 3]
    (.node [2, 2, 2, 1] (.node [0] .nil .nil) .nil) (.node [2, 1] .nil .nil)) (.node [2, 1]
    (.node [1] .nil .nil) (.node [2, 1] .nil .nil)))) (.node [2, 2, 0] (.node [2, 2, 1]
    (.node [2, 2, 2, 1, 2, 1] (.node [2, 1] (.node [2, 1] .nil .nil) .nil) (.node [2] .nil .nil))
    (.node [2, 2, 2, 1, 3, 1] (.node [2, 2, 2, 3, 2, 2, 2, 3] (.node [2, 0] .nil .nil) .nil)
    (.node [2, 3] .nil .nil))) (.node [2, 3] (.node [0] (.node [2, 2, 3]
    (.node [2, 0] .nil .nil) .nil) (.node [2, 3, 3, 3, 3, 3, 3, 3] .nil .nil)) (.node [2, 1, 2]
    (.node [2, 1] .nil .nil) (.node [2, 0] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0afff (.node 0x6dff81ffc0afde (.node 0x6dff81ffc0bffb
    (.node 0x6dff81ffc0efff (.node 0x6dff81ffc0fffe .nil .nil) .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0ff5f (.node 0x6dff81ffc0ff1b
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc0ef7f .nil .nil)))
    (.node 0x6dff81ffc02fd6 (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff7b
    (.node 0x6dff81ffc0fffe .nil .nil) .nil) (.node 0x6dff81ffc0ffff .nil .nil))
    (.node 0x6dff81ffc0efff (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)))) (.node 0x6dff81ffc0ef7b (.node 0x6dff81ffc0afd6
    (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0ff5f
    (.node 0x6dff81ffc00fd6 .nil .nil) .nil) (.node 0x6dff81ffc0ff7f .nil .nil)))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0afd6 (.node 0x6dff81ffc0ffbf
    (.node 0x6dff81ffc0effe .nil .nil) .nil) (.node 0x6dff81ffc00fd7 .nil .nil))
    (.node 0x6dff81ffc0effd (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x6dff81ffc0fffb .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 120) (movR64M64Effect (π.pc code 120) 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 120) (ForAllInputs (DataLoadPre (π.pc code 120) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 120) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 120) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 26, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 117) (movR64R64Effect (π.pc code 117) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 117) (fun s => s.RIP = (π.pc code 117)) (movR64R64Effect (π.pc code 117) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 118) (ForAllInputs (DataStorePre (π.pc code 118) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 118) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 118) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[0, 4]
    (.letOp (n := 58) (.out (π.pc code 119) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 120)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 119) (ForAllInputs (DataPushPre (π.pc code 119))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 120)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.const ⟨64, π.pc code 120⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ { target := .local 36, kept := #v[], arity := rfl, guard := some (Fin.last 60) })))))))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 115) (movR64R64Effect (π.pc code 115) 12 2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 2] []) (.reg (.gpr 12))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 115) (fun s => s.RIP = (π.pc code 115)) (movR64R64Effect (π.pc code 115) 12 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 22, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b33 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 22, RegMap.args (entryMap (live 33)) 55⟩)

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 112) (testM8Imm8Effect (π.pc code 112) 3 (.base 3 .none) 0x10) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 112) (ForAllInputs (DataLoadPre (π.pc code 112) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 112) + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect (π.pc code 112) 3 (.base 3 .none) 0x10) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 33, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 109) (xorR32R32Effect (π.pc code 109) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (xorR32R32Effect (π.pc code 109) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 110) (cmpR64R64Effect (π.pc code 110) 13 12) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 12] []) (.flag .ZF)) #v[13, 12]
    (.letOp (n := 58) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (cmpR64R64Effect (π.pc code 110) 13 12) (Reg.operands [.gpr 13, .gpr 12] [])) #v[13, 12]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 25, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 32, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 107) (movR64R64Effect (π.pc code 107) 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 107) (fun s => s.RIP = (π.pc code 107)) (movR64R64Effect (π.pc code 107) 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 105) (testR32R32Effect (π.pc code 105) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 105) (fun s => s.RIP = (π.pc code 105)) (testR32R32Effect (π.pc code 105) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 103) (movR64R64Effect (π.pc code 103) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (movR64R64Effect (π.pc code 103) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 104) (callEffect (fun _ => (π.sym "__uflow")) (π.pc code 105)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 104) (ForAllInputs (DataPushPre (π.pc code 104))) (callEffect (fun _ => (π.sym "__uflow")) (π.pc code 105)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 105⟩) #v[]
    (.terminate (.call ⟨.fn "__uflow", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 29, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR64R64Effect (π.pc code 102) 12 2) (EffectPart.reads (.reg (.gpr 12)) [.gpr 2] []) (.reg (.gpr 12))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (movR64R64Effect (π.pc code 102) 12 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 94) (addR64Imm8Effect (π.pc code 94) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (addR64Imm8Effect (π.pc code 94) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 95) (popR64Effect (π.pc code 95) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 95) (popR64Effect (π.pc code 95) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 95) (ForAllInputs (DataPopPre (π.pc code 95))) (popR64Effect (π.pc code 95) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 96) (popR64Effect (π.pc code 96) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 96) (popR64Effect (π.pc code 96) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 96) (ForAllInputs (DataPopPre (π.pc code 96))) (popR64Effect (π.pc code 96) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 97) (popR64Effect (π.pc code 97) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 97) (popR64Effect (π.pc code 97) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 97) (ForAllInputs (DataPopPre (π.pc code 97))) (popR64Effect (π.pc code 97) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 98) (popR64Effect (π.pc code 98) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 98) (popR64Effect (π.pc code 98) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 98) (ForAllInputs (DataPopPre (π.pc code 98))) (popR64Effect (π.pc code 98) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 99) (popR64Effect (π.pc code 99) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 99) (popR64Effect (π.pc code 99) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 99) (ForAllInputs (DataPopPre (π.pc code 99))) (popR64Effect (π.pc code 99) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 100) (popR64Effect (π.pc code 100) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 100) (popR64Effect (π.pc code 100) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 100) (ForAllInputs (DataPopPre (π.pc code 100))) (popR64Effect (π.pc code 100) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 101) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 101) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 101) (ForAllInputs (DataRetPre (π.pc code 101))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 92) (testR32R32Effect (π.pc code 92) 3 14 14) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 14] []) (.flag .ZF)) #v[14, 14]
    (.letOp (n := 56) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (testR32R32Effect (π.pc code 92) 3 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 35, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 26, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 91) (movR64R64Effect (π.pc code 91) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (movR64R64Effect (π.pc code 91) 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 25, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 90) (ForAllInputs (DataStorePre (π.pc code 90) (fun s => AddrMode.addr (.sib 12 none 0 .none) s ((π.pc code 90) + BitVec.ofNat 64 5)) 1)) (movM8Imm8RexEffect (π.pc code 90) (.sib 12 none 0 .none) 0x0) (Reg.operands [.gpr 12] [])) #v[12]
    (.terminate (.br ⟨.local 24, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (testR64R64Effect (π.pc code 88) 13 13) (EffectPart.reads (.flag .ZF) [.gpr 13, .gpr 13] []) (.flag .ZF)) #v[13, 13]
    (.letOp (n := 56) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (testR64R64Effect (π.pc code 88) 13 13) (Reg.operands [.gpr 13, .gpr 13] [])) #v[13, 13]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 23, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 87) (ForAllInputs (DataRmwPre (π.pc code 87) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 87) + BitVec.ofNat 64 4)) 8)) (addMREffect (π.pc code 87) 4 64 5 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 5, .gpr 3] [])) #v[5, 3]
    (.terminate (.br ⟨.local 22, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (subR64R64Effect (π.pc code 79) 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6] []) (.reg (.gpr 0))) #v[0, 6]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (subR64R64Effect (π.pc code 79) 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[0, 6]
    (.letOp (n := 57) (.out (π.pc code 80) (movR64R64Effect (π.pc code 80) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (movR64R64Effect (π.pc code 80) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 81) (leaR64Effect (π.pc code 81) 5 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 0] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (leaR64Effect (π.pc code 81) 5 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 82) (cmpR64R64Effect (π.pc code 82) 5 2) (EffectPart.reads (.flag .CF) [.gpr 5, .gpr 2] []) (.flag .CF)) #v[59, 2]
    (.letOp (n := 62) (.out (π.pc code 82) (cmpR64R64Effect (π.pc code 82) 5 2) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 2] []) (.flag .ZF)) #v[59, 2]
    (.letOp (n := 63) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (cmpR64R64Effect (π.pc code 82) 5 2) (Reg.operands [.gpr 5, .gpr 2] [])) #v[59, 2]
    (.letOp (n := 64) (.out (π.pc code 83) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 83) 4 5 2)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 5))) #v[59, 2, 61, 62]
    (.letOp (n := 65) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 83) 4 5 2)) (Reg.operands [.gpr 5, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[59, 2, 61, 62]
    (.letOp (n := 66) (.out (π.pc code 84) (movR64R64Effect (π.pc code 84) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[64]
    (.letOp (n := 67) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR64R64Effect (π.pc code 84) 2 5) (Reg.operands [.gpr 5] [])) #v[64]
    (.letOp (n := 68) (.out (π.pc code 85) (addR64R64Effect (π.pc code 85) 12 5) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 5] []) (.reg (.gpr 12))) #v[12, 64]
    (.letOp (n := 69) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (addR64R64Effect (π.pc code 85) 12 5) (Reg.operands [.gpr 12, .gpr 5] [])) #v[12, 64]
    (.letOp (n := 70) (.out (π.pc code 86) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 87)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 71) (.exec (π.pc code 86) (ForAllInputs (DataPushPre (π.pc code 86))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 87)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 72) (.const ⟨64, π.pc code 87⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 55), (1, 1), (2, 66), (3, 3), (4, 70), (5, 64), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 68), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ { target := .local 21, kept := #v[], arity := rfl, guard := some (Fin.last 72) })))))))))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 75) (movR64M64Effect (π.pc code 75) 6 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 3] []) (.reg (.gpr 6))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 75) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 75) 6 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 76) (movsxdR64R32Effect (π.pc code 76) 3 2 15) (EffectPart.reads (.reg (.gpr 2)) [.gpr 15] []) (.reg (.gpr 2))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movsxdR64R32Effect (π.pc code 76) 3 2 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 77) (testR64R64Effect (π.pc code 77) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 60) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (testR64R64Effect (π.pc code 77) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (6, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (subR64R64Effect (π.pc code 72) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7] []) (.reg (.gpr 2))) #v[2, 7]
    (.letOp (n := 56) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (subR64R64Effect (π.pc code 72) 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[2, 7]
    (.letOp (n := 57) (.out (π.pc code 73) (movR32Imm32Effect (π.pc code 73) 5 6 0xa) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (movR32Imm32Effect (π.pc code 73) 5 6 0xa) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 74) (callEffect (fun _ => (π.sym "memchr")) (π.pc code 75)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 74) (ForAllInputs (DataPushPre (π.pc code 74))) (callEffect (fun _ => (π.sym "memchr")) (π.pc code 75)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 75⟩) #v[]
    (.terminate (.call ⟨.fn "memchr", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 59), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 19, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (movR64M64Effect (π.pc code 68) 7 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 68) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 68) 7 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 69) (movR64M64Effect (π.pc code 69) 2 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 69) (ForAllInputs (DataLoadPre (π.pc code 69) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 69) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 69) 2 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 70) (cmpR64R64Effect (π.pc code 70) 7 2) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 2] []) (.flag .ZF)) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (cmpR64R64Effect (π.pc code 70) 7 2) (Reg.operands [.gpr 7, .gpr 2] [])) #v[55, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 28, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (testR32R32Effect (π.pc code 66) 3 15 15) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 15] []) (.flag .ZF)) #v[15, 15]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (testR32R32Effect (π.pc code 66) 3 15 15) (Reg.operands [.gpr 15, .gpr 15] [])) #v[15, 15]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 61) (ForAllInputs (DataStorePre (π.pc code 61) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 61) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 61) 2 0 (.base 2 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 56) (.out (π.pc code 62) (subR32Imm8Effect (π.pc code 62) 4 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 57) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (subR32Imm8Effect (π.pc code 62) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 58) (.out (π.pc code 63) (leaR64Effect (π.pc code 63) 12 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 12)) [.gpr 2] []) (.reg (.gpr 12))) #v[2]
    (.letOp (n := 59) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (leaR64Effect (π.pc code 63) 12 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 60) (.out (π.pc code 64) (cmpAlImm8Effect (π.pc code 64) 0xa) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 61) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (cmpAlImm8Effect (π.pc code 64) 0xa) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 62) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 56), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 58), (13, 13), (14, 14), (15, 56), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 58) (leaR64Effect (π.pc code 58) 1 (.base 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (leaR64Effect (π.pc code 58) 1 (.base 0 (.d8 0x1))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 59) (ForAllInputs (DataStorePre (π.pc code 59) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 59) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 59) 1 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 1, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 58) (.out (π.pc code 60) (movzxR32M8Effect (π.pc code 60) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 60) (ForAllInputs (DataLoadPre (π.pc code 60) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 60) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 60) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 58), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 56) (cmpR64M64Effect (π.pc code 56) 0 (.base 3 (.d8 0x10))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 3] []) (.flag .ZF)) #v[0, 3]
    (.letOp (n := 56) (.exec (π.pc code 56) (ForAllInputs (DataLoadPre (π.pc code 56) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 56) + BitVec.ofNat 64 4)) 8)) (cmpR64M64Effect (π.pc code 56) 0 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[0, 3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (movR64M64Effect (π.pc code 50) 0 (.base 3 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 50) (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 50) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 50) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 51) (leaR64Effect (π.pc code 51) 2 (.sib 12 (some 5) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12, .gpr 5] []) (.reg (.gpr 2))) #v[12, 5]
    (.letOp (n := 58) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (leaR64Effect (π.pc code 51) 2 (.sib 12 (some 5) 0 .none)) (Reg.operands [.gpr 12, .gpr 5] [])) #v[12, 5]
    (.letOp (n := 59) (.out (π.pc code 52) (addR64R64Effect (π.pc code 52) 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 5] []) (.reg (.gpr 0))) #v[55, 5]
    (.letOp (n := 60) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (addR64R64Effect (π.pc code 52) 0 5) (Reg.operands [.gpr 0, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 61) (.exec (π.pc code 53) (ForAllInputs (DataStorePre (π.pc code 53) (fun s => AddrMode.addr (.base 3 (.d8 0x8)) s ((π.pc code 53) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 53) 0 (.base 3 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 62) (.out (π.pc code 54) (subR32R32Effect (π.pc code 54) 3 15 5) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15, .gpr 5] []) (.reg (.gpr 15))) #v[15, 5]
    (.letOp (n := 63) (.out (π.pc code 54) (subR32R32Effect (π.pc code 54) 3 15 5) (EffectPart.reads (.flag .ZF) [.gpr 15, .gpr 5] []) (.flag .ZF)) #v[15, 5]
    (.letOp (n := 64) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (subR32R32Effect (π.pc code 54) 3 15 5) (Reg.operands [.gpr 15, .gpr 5] [])) #v[15, 5]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 34, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 13, RegMap.args [(0, 59), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (movR64M64Effect (π.pc code 43) 5 (.base 3 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 5)) [.gpr 3] []) (.reg (.gpr 5))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 43) (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.base 3 (.d8 0x10)) s ((π.pc code 43) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 43) 5 (.base 3 (.d8 0x10))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 44) (movR64R64Effect (π.pc code 44) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR64R64Effect (π.pc code 44) 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 45) (subR64R64Effect (π.pc code 45) 5 6) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 6] []) (.reg (.gpr 5))) #v[55, 6]
    (.letOp (n := 60) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (subR64R64Effect (π.pc code 45) 5 6) (Reg.operands [.gpr 5, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 61) (.out (π.pc code 46) (cmpR64R64Effect (π.pc code 46) 5 2) (EffectPart.reads (.flag .CF) [.gpr 5, .gpr 2] []) (.flag .CF)) #v[59, 2]
    (.letOp (n := 62) (.out (π.pc code 46) (cmpR64R64Effect (π.pc code 46) 5 2) (EffectPart.reads (.flag .ZF) [.gpr 5, .gpr 2] []) (.flag .ZF)) #v[59, 2]
    (.letOp (n := 63) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (cmpR64R64Effect (π.pc code 46) 5 2) (Reg.operands [.gpr 5, .gpr 2] [])) #v[59, 2]
    (.letOp (n := 64) (.out (π.pc code 47) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 47) 4 5 2)) (EffectPart.reads (.reg (.gpr 5)) [.gpr 5, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 5))) #v[59, 2, 61, 62]
    (.letOp (n := 65) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (atFlags (condHolds 7) (cmovR64R64Effect (π.pc code 47) 4 5 2)) (Reg.operands [.gpr 5, .gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[59, 2, 61, 62]
    (.letOp (n := 66) (.out (π.pc code 48) (movR64R64Effect (π.pc code 48) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[64]
    (.letOp (n := 67) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR64R64Effect (π.pc code 48) 2 5) (Reg.operands [.gpr 5] [])) #v[64]
    (.letOp (n := 68) (.out (π.pc code 49) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 50)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 69) (.exec (π.pc code 49) (ForAllInputs (DataPushPre (π.pc code 49))) (callEffect (fun _ => (π.sym "memcpy")) (π.pc code 50)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 70) (.const ⟨64, π.pc code 50⟩) #v[]
    (.terminate (.call ⟨.fn "memcpy", RegMap.args [(0, 0), (1, 1), (2, 66), (3, 3), (4, 68), (5, 64), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 70) })))))))))))))))))

@[cfg_block] noncomputable def b10 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 10)) 55⟩)

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (movR64R64Effect (π.pc code 40) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (movR64R64Effect (π.pc code 40) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 41) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 42)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 41) (ForAllInputs (DataPushPre (π.pc code 41))) (callEffect (fun _ => (π.sym "__unlockfile")) (π.pc code 42)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 42⟩) #v[]
    (.terminate (.call ⟨.fn "__unlockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 10, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movR32M32LowEffect (π.pc code 34) 2 (.base 3 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 34) (ForAllInputs (DataLoadPre (π.pc code 34) (fun s => AddrMode.addr (.base 3 (.d32 0x88)) s ((π.pc code 34) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 34) 2 (.base 3 (.d32 0x88))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 35) (leaR32Effect (π.pc code 35) 3 0 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (leaR32Effect (π.pc code 35) 3 0 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 36) (orR32R32Effect (π.pc code 36) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (orR32R32Effect (π.pc code 36) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.exec (π.pc code 37) (ForAllInputs (DataStorePre (π.pc code 37) (fun s => AddrMode.addr (.base 3 (.d32 0x88)) s ((π.pc code 37) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 37) 0 (.base 3 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 62) (.out (π.pc code 38) (testR32R32Effect (π.pc code 38) 3 14 14) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 14] []) (.flag .ZF)) #v[14, 14]
    (.letOp (n := 63) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (testR32R32Effect (π.pc code 38) 3 14 14) (Reg.operands [.gpr 14, .gpr 14] [])) #v[14, 14]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 4, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 9, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movR32R32Effect (π.pc code 31) 3 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0] []) (.reg (.gpr 14))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR32R32Effect (π.pc code 31) 3 14 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 32) (cmpR32Imm8Effect (π.pc code 32) 4 15 0x1) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 58) (.out (π.pc code 32) (cmpR32Imm8Effect (π.pc code 32) 4 15 0x1) (EffectPart.reads (.flag .SF) [.gpr 15] []) (.flag .SF)) #v[15]
    (.letOp (n := 59) (.out (π.pc code 32) (cmpR32Imm8Effect (π.pc code 32) 4 15 0x1) (EffectPart.reads (.flag .OF) [.gpr 15] []) (.flag .OF)) #v[15]
    (.letOp (n := 60) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (cmpR32Imm8Effect (π.pc code 32) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 55), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (movR64R64Effect (π.pc code 29) 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR64R64Effect (π.pc code 29) 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 30) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 31)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 30) (ForAllInputs (DataPushPre (π.pc code 30))) (callEffect (fun _ => (π.sym "__lockfile")) (π.pc code 31)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 31⟩) #v[]
    (.terminate (.call ⟨.fn "__lockfile", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 7, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 26) (ForAllInputs (DataStorePre (π.pc code 26) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 26) + BitVec.ofNat 64 5)) 1)) (movM8Imm8RexEffect (π.pc code 26) (.base 13 (.d8 0x0)) 0x0) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 56) (.out (π.pc code 27) (movR64R64Effect (π.pc code 27) 0 13) (EffectPart.reads (.reg (.gpr 0)) [.gpr 13] []) (.reg (.gpr 0))) #v[13]
    (.letOp (n := 57) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR64R64Effect (π.pc code 27) 0 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 26, RegMap.args [(0, 56), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (xorR32R32Effect (π.pc code 23) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (xorR32R32Effect (π.pc code 23) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 24) (cmpR32Imm8Effect (π.pc code 24) 4 15 0x1) (EffectPart.reads (.flag .ZF) [.gpr 15] []) (.flag .ZF)) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (cmpR32Imm8Effect (π.pc code 24) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 26, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR32M32LowEffect (π.pc code 19) 2 (.base 2 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.base 2 (.d32 0x88)) s ((π.pc code 19) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 19) 2 (.base 2 (.d32 0x88))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 20) (leaR32Effect (π.pc code 20) 3 0 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR32Effect (π.pc code 20) 3 0 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 21) (orR32R32Effect (π.pc code 21) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (orR32R32Effect (π.pc code 21) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.base 3 (.d32 0x88)) s ((π.pc code 22) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 22) 0 (.base 3 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[59, 3]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (subR32Imm8Effect (π.pc code 16) 4 15 0x1) (EffectPart.reads (.reg (.gpr 15)) [.gpr 15] []) (.reg (.gpr 15))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (subR32Imm8Effect (π.pc code 16) 4 15 0x1) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 17) (movR64R64Effect (π.pc code 17) 12 13) (EffectPart.reads (.reg (.gpr 12)) [.gpr 13] []) (.reg (.gpr 12))) #v[13]
    (.letOp (n := 58) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 12 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (xorR32R32Effect (π.pc code 13) 3 14 14) (EffectPart.reads (.reg (.gpr 14)) [] []) (.reg (.gpr 14))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (xorR32R32Effect (π.pc code 13) 3 14 14) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 14) (cmpR32Imm8Effect (π.pc code 14) 3 6 0x1) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 58) (.out (π.pc code 14) (cmpR32Imm8Effect (π.pc code 14) 3 6 0x1) (EffectPart.reads (.flag .SF) [.gpr 6] []) (.flag .SF)) #v[6]
    (.letOp (n := 59) (.out (π.pc code 14) (cmpR32Imm8Effect (π.pc code 14) 3 6 0x1) (EffectPart.reads (.flag .OF) [.gpr 6] []) (.flag .OF)) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (cmpR32Imm8Effect (π.pc code 14) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.pure (condOp 14)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 55), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 55), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32R32Effect (π.pc code 1) 3 15 6) (EffectPart.reads (.reg (.gpr 15)) [.gpr 6] []) (.reg (.gpr 15))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 3 15 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[59, 13]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[59, 13]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 13 7) (EffectPart.reads (.reg (.gpr 13)) [.gpr 7] []) (.reg (.gpr 13))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 13 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[61, 12]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[61, 12]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 71) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 3 2) (EffectPart.reads (.reg (.gpr 3)) [.gpr 2] []) (.reg (.gpr 3))) #v[2]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 3 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 73) (.out (π.pc code 9) (subR64Imm8Effect (π.pc code 9) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 74) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (subR64Imm8Effect (π.pc code 9) 4 0x18) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 75) (.out (π.pc code 10) (movR32M32LowEffect (π.pc code 10) 0 (.base 2 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 76) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.base 2 (.d32 0x8c)) s ((π.pc code 10) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 10) 0 (.base 2 (.d32 0x8c))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 77) (.out (π.pc code 11) (testR32R32Effect (π.pc code 11) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[75, 75]
    (.letOp (n := 78) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (testR32R32Effect (π.pc code 11) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[75, 75]
    (.letOp (n := 79) (.pure (condOp 9)) #v[77]
    (.terminate (.condBr (Fin.last 79) ⟨.local 6, RegMap.args [(0, 75), (1, 1), (2, 2), (3, 71), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 14), (15, 57), (20, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩ ⟨.local 1, RegMap.args [(0, 75), (1, 1), (2, 2), (3, 71), (4, 73), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 63), (14, 14), (15, 57), (20, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) (.node
    (b35 π) .nil .nil) .nil) (.node (b27 π) .nil .nil))) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π) .nil .nil)) (.node (b13 π) (.node
    (b21 π) .nil .nil) (.node (b29 π) .nil .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) (.node (b32 π) .nil .nil) .nil) (.node (b24 π) .nil .nil)) (.node (b12 π)
    (.node (b20 π) (.node (b36 π) .nil .nil) .nil) (.node (b28 π) .nil .nil))) (.node (b6 π)
    (.node (b10 π) (.node (b18 π) (.node (b34 π) .nil .nil) .nil) (.node (b26 π) .nil .nil))
    (.node (b14 π) (.node (b22 π) .nil .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"fgets", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40862b : Nat := 0
noncomputable abbrev block_0x40864c : Nat := 1
noncomputable abbrev block_0x408654 : Nat := 2
noncomputable abbrev block_0x408660 : Nat := 3
noncomputable abbrev block_0x408671 : Nat := 4
noncomputable abbrev block_0x40867d : Nat := 5
noncomputable abbrev block_0x40868a : Nat := 6
noncomputable abbrev block_0x408692 : Nat := 7
noncomputable abbrev block_0x40869b : Nat := 8
noncomputable abbrev block_0x4086b1 : Nat := 9
noncomputable abbrev block_0x4086b9 : Nat := 10
noncomputable abbrev block_0x4086bb : Nat := 11
noncomputable abbrev block_0x4086d4 : Nat := 12
noncomputable abbrev block_0x4086ec : Nat := 13
noncomputable abbrev block_0x4086f6 : Nat := 14
noncomputable abbrev block_0x408701 : Nat := 15
noncomputable abbrev block_0x40870f : Nat := 16
noncomputable abbrev block_0x408714 : Nat := 17
noncomputable abbrev block_0x408721 : Nat := 18
noncomputable abbrev block_0x40872e : Nat := 19
noncomputable abbrev block_0x40873a : Nat := 20
noncomputable abbrev block_0x408756 : Nat := 21
noncomputable abbrev block_0x40875a : Nat := 22
noncomputable abbrev block_0x40875f : Nat := 23
noncomputable abbrev block_0x408764 : Nat := 24
noncomputable abbrev block_0x408767 : Nat := 25
noncomputable abbrev block_0x40876c : Nat := 26
noncomputable abbrev block_0x40877b : Nat := 27
noncomputable abbrev block_0x40877e : Nat := 28
noncomputable abbrev block_0x408786 : Nat := 29
noncomputable abbrev block_0x40878a : Nat := 30
noncomputable abbrev block_0x408792 : Nat := 31
noncomputable abbrev block_0x408799 : Nat := 32
noncomputable abbrev block_0x40879e : Nat := 33
noncomputable abbrev block_0x4087a0 : Nat := 34
noncomputable abbrev block_0x4087a5 : Nat := 35
noncomputable abbrev block_0x4087b2 : Nat := 36

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 37 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 37 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.fgets
