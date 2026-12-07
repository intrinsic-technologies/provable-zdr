/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_406820

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x89, 0xC9, 0x41, 0x83, 0xE1, 0x18, 0x4E, 0x8D, 0x04, 0x0E, 0x4D, 0x85, 0xC9, 0x74, 0x30,
    0x4E, 0x8D, 0x14, 0x0A, 0x45, 0x31, 0xDB, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x4A, 0x8B, 0x04, 0x1E, 0x4A, 0x8B, 0x3C, 0x1A, 0x48, 0x39, 0xF8, 0x0F, 0x85, 0xAD, 0x00, 0x00,
    0x00, 0x49, 0x83, 0xC3, 0x08, 0x4D, 0x39, 0xD9, 0x75, 0xE6, 0x4C, 0x89, 0xD2, 0x4C, 0x89, 0xC6,
    0x41, 0x89, 0xC9, 0x41, 0x83, 0xE1, 0x04, 0x4A, 0x8D, 0x04, 0x0E, 0x4D, 0x85, 0xC9, 0x74, 0x2F,
    0x4E, 0x8D, 0x14, 0x0A, 0x45, 0x31, 0xDB, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x43, 0x8B, 0x34, 0x18, 0x42, 0x8B, 0x3C, 0x1A, 0x39, 0xFE, 0x0F, 0x85, 0xAD, 0x00, 0x00, 0x00,
    0x49, 0x83, 0xC3, 0x04, 0x4D, 0x39, 0xD9, 0x75, 0xE7, 0x4C, 0x89, 0xD2, 0x48, 0x89, 0xC6, 0x41,
    0x89, 0xC9, 0x41, 0x83, 0xE1, 0x02, 0x74, 0x38, 0x4C, 0x01, 0xCE, 0x4E, 0x8D, 0x14, 0x0A, 0x45,
    0x31, 0xDB, 0x66, 0x66, 0x66, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x46, 0x0F, 0xB7, 0x04, 0x18, 0x42, 0x0F, 0xB7, 0x3C, 0x1A, 0x66, 0x41, 0x39, 0xF8, 0x0F, 0x85,
    0x94, 0x00, 0x00, 0x00, 0x49, 0x83, 0xC3, 0x02, 0x4D, 0x39, 0xD9, 0x75, 0xE3, 0x4C, 0x89, 0xD2,
    0x31, 0xC0, 0xF6, 0xC1, 0x01, 0x0F, 0x84, 0xA3, 0x00, 0x00, 0x00, 0x0F, 0xB6, 0x0E, 0x0F, 0xB6,
    0x12, 0x38, 0xD1, 0x0F, 0x84, 0x95, 0x00, 0x00, 0x00, 0x29, 0xD1, 0x89, 0xC8, 0xC3, 0x39, 0xF8,
    0x75, 0x0D, 0x48, 0xC1, 0xEF, 0x20, 0x48, 0xC1, 0xE8, 0x20, 0x48, 0x39, 0xF8, 0x74, 0x72, 0x66,
    0x39, 0xF8, 0x75, 0x0A, 0xC1, 0xEF, 0x10, 0xC1, 0xE8, 0x10, 0x39, 0xF8, 0x74, 0x63, 0x40, 0x38,
    0xF8, 0x75, 0x11, 0x0F, 0xB7, 0xFF, 0xC1, 0xEF, 0x08, 0x0F, 0xB7, 0xC0, 0xC1, 0xE8, 0x08, 0x66,
    0x39, 0xF8, 0x74, 0x4D, 0x0F, 0xB6, 0xC0, 0x40, 0x0F, 0xB6, 0xCF, 0xEB, 0x4F, 0x66, 0x39, 0xFE,
    0x75, 0x0A, 0xC1, 0xEF, 0x10, 0xC1, 0xEE, 0x10, 0x39, 0xFE, 0x74, 0x35, 0x40, 0x38, 0xFE, 0x75,
    0x11, 0x0F, 0xB7, 0xFF, 0xC1, 0xEF, 0x08, 0x0F, 0xB7, 0xF6, 0xC1, 0xEE, 0x08, 0x66, 0x39, 0xFE,
    0x74, 0x1F, 0x40, 0x0F, 0xB6, 0xC6, 0xEB, 0x20, 0x41, 0x38, 0xF8, 0x75, 0x17, 0x0F, 0xB7, 0xFF,
    0xC1, 0xEF, 0x08, 0x45, 0x0F, 0xB7, 0xC0, 0x41, 0xC1, 0xE8, 0x08, 0x66, 0x41, 0x39, 0xF8, 0x75,
    0x03, 0x31, 0xC0, 0xC3, 0x41, 0x0F, 0xB6, 0xC0, 0x40, 0x0F, 0xB6, 0xCF, 0x29, 0xC8, 0xC3]
  instrs := [(0x0, 3), (0x3, 4), (0x7, 4), (0xb, 3), (0xe, 2), (0x10, 4), (0x14, 3), (0x17, 9),
    (0x20, 4), (0x24, 4), (0x28, 3), (0x2b, 6), (0x31, 4), (0x35, 3), (0x38, 2), (0x3a, 3),
    (0x3d, 3), (0x40, 3), (0x43, 4), (0x47, 4), (0x4b, 3), (0x4e, 2), (0x50, 4), (0x54, 3),
    (0x57, 9), (0x60, 4), (0x64, 4), (0x68, 2), (0x6a, 6), (0x70, 4), (0x74, 3), (0x77, 2),
    (0x79, 3), (0x7c, 3), (0x7f, 3), (0x82, 4), (0x86, 2), (0x88, 3), (0x8b, 4), (0x8f, 3),
    (0x92, 14), (0xa0, 5), (0xa5, 5), (0xaa, 4), (0xae, 6), (0xb4, 4), (0xb8, 3), (0xbb, 2),
    (0xbd, 3), (0xc0, 2), (0xc2, 3), (0xc5, 6), (0xcb, 3), (0xce, 3), (0xd1, 2), (0xd3, 6),
    (0xd9, 2), (0xdb, 2), (0xdd, 1), (0xde, 2), (0xe0, 2), (0xe2, 4), (0xe6, 4), (0xea, 3),
    (0xed, 2), (0xef, 3), (0xf2, 2), (0xf4, 3), (0xf7, 3), (0xfa, 2), (0xfc, 2), (0xfe, 3),
    (0x101, 2), (0x103, 3), (0x106, 3), (0x109, 3), (0x10c, 3), (0x10f, 3), (0x112, 2), (0x114, 3),
    (0x117, 4), (0x11b, 2), (0x11d, 3), (0x120, 2), (0x122, 3), (0x125, 3), (0x128, 2), (0x12a, 2),
    (0x12c, 3), (0x12f, 2), (0x131, 3), (0x134, 3), (0x137, 3), (0x13a, 3), (0x13d, 3), (0x140, 2),
    (0x142, 4), (0x146, 2), (0x148, 3), (0x14b, 2), (0x14d, 3), (0x150, 3), (0x153, 4), (0x157, 4),
    (0x15b, 4), (0x15f, 2), (0x161, 2), (0x163, 1), (0x164, 4), (0x168, 4), (0x16c, 2), (0x16e, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0xb (.node 0x17 (.node 0x3a (.node 0x77
    (.node 0xea .nil .nil) (.node 0x140 .nil .nil)) (.node 0xbb (.node 0x114 .nil .nil)
    (.node 0x16e .nil .nil))) (.node 0x54 (.node 0x8f (.node 0xfe .nil .nil)
    (.node 0x157 .nil .nil)) (.node 0xd3 (.node 0x12a .nil .nil) .nil))) (.node 0x2b (.node 0x47
    (.node 0x82 (.node 0xf4 .nil .nil) (.node 0x14b .nil .nil)) (.node 0xc5
    (.node 0x120 .nil .nil) .nil)) (.node 0x68 (.node 0xaa (.node 0x109 .nil .nil)
    (.node 0x163 .nil .nil)) (.node 0xde (.node 0x134 .nil .nil) .nil)))) (.node 0x10 (.node 0x24
    (.node 0x40 (.node 0x7c (.node 0xef .nil .nil) (.node 0x146 .nil .nil)) (.node 0xc0
    (.node 0x11b .nil .nil) .nil)) (.node 0x60 (.node 0xa0 (.node 0x103 .nil .nil)
    (.node 0x15f .nil .nil)) (.node 0xdb (.node 0x12f .nil .nil) .nil))) (.node 0x35 (.node 0x4e
    (.node 0x88 (.node 0xfa .nil .nil) (.node 0x150 .nil .nil)) (.node 0xce
    (.node 0x125 .nil .nil) .nil)) (.node 0x70 (.node 0xb4 (.node 0x10f .nil .nil)
    (.node 0x168 .nil .nil)) (.node 0xe2 (.node 0x13a .nil .nil) .nil))))) (.node 0x7 (.node 0xe
    (.node 0x20 (.node 0x3d (.node 0x79 (.node 0xed .nil .nil) (.node 0x142 .nil .nil))
    (.node 0xbd (.node 0x117 .nil .nil) .nil)) (.node 0x57 (.node 0x92 (.node 0x101 .nil .nil)
    (.node 0x15b .nil .nil)) (.node 0xd9 (.node 0x12c .nil .nil) .nil))) (.node 0x31 (.node 0x4b
    (.node 0x86 (.node 0xf7 .nil .nil) (.node 0x14d .nil .nil)) (.node 0xcb
    (.node 0x122 .nil .nil) .nil)) (.node 0x6a (.node 0xae (.node 0x10c .nil .nil)
    (.node 0x164 .nil .nil)) (.node 0xe0 (.node 0x137 .nil .nil) .nil)))) (.node 0x14 (.node 0x28
    (.node 0x43 (.node 0x7f (.node 0xf2 .nil .nil) (.node 0x148 .nil .nil)) (.node 0xc2
    (.node 0x11d .nil .nil) .nil)) (.node 0x64 (.node 0xa5 (.node 0x106 .nil .nil)
    (.node 0x161 .nil .nil)) (.node 0xdd (.node 0x131 .nil .nil) .nil))) (.node 0x38 (.node 0x50
    (.node 0x8b (.node 0xfc .nil .nil) (.node 0x153 .nil .nil)) (.node 0xd1
    (.node 0x128 .nil .nil) .nil)) (.node 0x74 (.node 0xb8 (.node 0x112 .nil .nil)
    (.node 0x16c .nil .nil)) (.node 0xe6 (.node 0x13d .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0x5 (.node 0xc (.node 0x19 (.node 0x31 (.node 0x64 .nil .nil) .nil)
    (.node 0x49 .nil .nil)) (.node 0x25 (.node 0x3d (.node 0x6e .nil .nil) .nil)
    (.node 0x58 .nil .nil))) (.node 0x11 (.node 0x20 (.node 0x38 (.node 0x6c .nil .nil) .nil)
    (.node 0x52 .nil .nil)) (.node 0x2d (.node 0x43 .nil .nil) (.node 0x60 .nil .nil))))
    (.node 0x8 (.node 0xf (.node 0x1d (.node 0x34 (.node 0x6a .nil .nil) .nil)
    (.node 0x4f .nil .nil)) (.node 0x29 (.node 0x41 (.node 0x6f .nil .nil) .nil)
    (.node 0x5a .nil .nil))) (.node 0x16 (.node 0x22 (.node 0x3b (.node 0x6d .nil .nil) .nil)
    (.node 0x54 .nil .nil)) (.node 0x30 (.node 0x47 .nil .nil) (.node 0x62 .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f7ff, 0x6c00807fc0f7ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 1] (.node [2, 2, 1] (.node [2, 2, 1] (.node [2, 2, 2, 1] (.node [2, 2, 1]
    (.node [2, 2, 2, 2, 2, 1] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 1] .nil .nil))
    (.node [2, 2, 2, 1] (.node [2, 2, 2, 1] (.node [2] .nil .nil) .nil) (.node [2, 1] .nil .nil)))
    (.node [2, 2, 2, 2, 1] (.node [2, 2] (.node [2, 2, 3] (.node [2] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [2, 2, 1] (.node [2, 2, 2, 1] .nil .nil)
    (.node [2, 0] .nil .nil)))) (.node [2, 2, 2, 1] (.node [2, 2] (.node [2, 2, 1]
    (.node [2, 2, 2, 1] (.node [2, 3] .nil .nil) .nil) (.node [2, 2, 0] .nil .nil))
    (.node [2, 2, 2, 1] (.node [2, 1] (.node [3] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2, 1] .nil .nil))) (.node [2, 2, 1] (.node [2, 3, 1] (.node [2, 1]
    (.node [2] .nil .nil) .nil) (.node [2, 2, 2, 1] .nil .nil)) (.node [2]
    (.node [2, 1] .nil .nil) (.node [2, 1] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f4fe (.node 0x6c00807fc0f37e (.node 0x6c00807fc0fffe (.node 0x6c00807fc0ff3f
    (.node 0x6c00807fc0f7fe (.node 0x6c00807fc0f7fe .nil .nil) .nil)
    (.node 0x6c00807fc0f7ff .nil .nil)) (.node 0x6c00807fc0f27f (.node 0x6c00807fc0f7ff
    (.node 0x6c00807fc0f7ff .nil .nil) .nil) (.node 0x6c00807fc0f7fe .nil .nil)))
    (.node 0x6c00807fc0f5fe (.node 0x6c00807fc0f5bb (.node 0x6c00807fc0f7fe
    (.node 0x6c00807fc0f7fc .nil .nil) .nil) (.node 0x6c00807fc0f7fe .nil .nil))
    (.node 0x6c00807fc0ffff (.node 0x6c00807fc0f7ff .nil .nil)
    (.node 0x6c00807fc0f7fc .nil .nil)))) (.node 0x6c00807fc0ff7e (.node 0x6c00807fc0f5ba
    (.node 0x6c00807fc0ffbf (.node 0x6c00807fc0f7fd (.node 0x6c00807fc0f7fe .nil .nil) .nil)
    (.node 0x6c00807fc0f7fd .nil .nil)) (.node 0x6c00807fc0fe7f (.node 0x6c00807fc0f7ff
    (.node 0x6c00807fc0f7ff .nil .nil) .nil) (.node 0x6c00807fc0f7fe .nil .nil)))
    (.node 0x6c00807fc0f33f (.node 0x6c00807fc0f5ff (.node 0x6c00807fc0f7ff
    (.node 0x6c00807fc0f7fd .nil .nil) .nil) (.node 0x6c00807fc0f7fe .nil .nil))
    (.node 0x6c00807fc0f7fa (.node 0x6c00807fc0f7ff .nil .nil)
    (.node 0x6c00807fc0f7fe .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b36 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 111) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 111) (ForAllInputs (DataRetPre (π.pc code 111))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 110) (subR32R32Effect (π.pc code 110) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[0, 1]
    (.letOp (n := 56) (.exec (π.pc code 110) (fun s => s.RIP = (π.pc code 110)) (subR32R32Effect (π.pc code 110) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 1]
    (.terminate (.br ⟨.local 36, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 109) (movzxR32R8Effect (π.pc code 109) 4 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 109) (fun s => s.RIP = (π.pc code 109)) (movzxR32R8Effect (π.pc code 109) 4 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 35, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 108) (movzxR32R8Effect (π.pc code 108) 4 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (movzxR32R8Effect (π.pc code 108) 4 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 34, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 106) (xorR32R32Effect (π.pc code 106) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 106) (fun s => s.RIP = (π.pc code 106)) (xorR32R32Effect (π.pc code 106) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 107) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 107) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 107) (ForAllInputs (DataRetPre (π.pc code 107))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (movzxR32R16Effect (π.pc code 100) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movzxR32R16Effect (π.pc code 100) 3 7 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 101) (shrR32Effect (π.pc code 101) 3 7 8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (shrR32Effect (π.pc code 101) 3 7 8) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 102) (movzxR32R16Effect (π.pc code 102) 4 8 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 60) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (movzxR32R16Effect (π.pc code 102) 4 8 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 61) (.out (π.pc code 103) (shrR32Effect (π.pc code 103) 4 8 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 103) (fun s => s.RIP = (π.pc code 103)) (shrR32Effect (π.pc code 103) 4 8 8) (Reg.operands [.gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 104) (cmpR16R16Effect (π.pc code 104) 4 8 7) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 7] []) (.flag .ZF)) #v[61, 57]
    (.letOp (n := 64) (.exec (π.pc code 104) (fun s => s.RIP = (π.pc code 104)) (cmpR16R16Effect (π.pc code 104) 4 8 7) (Reg.operands [.gpr 8, .gpr 7] [])) #v[61, 57]
    (.letOp (n := 65) (.pure (condOp 5)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 33, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 61), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 32, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 61), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 98) (cmpR8R8Effect (π.pc code 98) 3 8 7) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 7] []) (.flag .ZF)) #v[8, 7]
    (.letOp (n := 56) (.exec (π.pc code 98) (fun s => s.RIP = (π.pc code 98)) (cmpR8R8Effect (π.pc code 98) 3 8 7) (Reg.operands [.gpr 8, .gpr 7] [])) #v[8, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 33, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 31, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (movzxR32R8Effect (π.pc code 96) 4 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (movzxR32R8Effect (π.pc code 96) 4 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 34, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 90) (movzxR32R16Effect (π.pc code 90) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movzxR32R16Effect (π.pc code 90) 3 7 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 91) (shrR32Effect (π.pc code 91) 3 7 8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (shrR32Effect (π.pc code 91) 3 7 8) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 92) (movzxR32R16Effect (π.pc code 92) 3 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (movzxR32R16Effect (π.pc code 92) 3 6 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 93) (shrR32Effect (π.pc code 93) 3 6 8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (shrR32Effect (π.pc code 93) 3 6 8) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 94) (cmpR16R16Effect (π.pc code 94) 3 6 7) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 7] []) (.flag .ZF)) #v[61, 57]
    (.letOp (n := 64) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (cmpR16R16Effect (π.pc code 94) 3 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[61, 57]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 32, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 29, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 61), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 88) (cmpR8R8Effect (π.pc code 88) 3 6 7) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 7] []) (.flag .ZF)) #v[6, 7]
    (.letOp (n := 56) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (cmpR8R8Effect (π.pc code 88) 3 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[6, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 29, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 28, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 84) (shrR32Effect (π.pc code 84) 3 7 16) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (shrR32Effect (π.pc code 84) 3 7 16) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 85) (shrR32Effect (π.pc code 85) 3 6 16) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (shrR32Effect (π.pc code 85) 3 6 16) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 86) (cmpR32R32Effect (π.pc code 86) 2 6 7) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 7] []) (.flag .ZF)) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 86) (fun s => s.RIP = (π.pc code 86)) (cmpR32R32Effect (π.pc code 86) 2 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[57, 55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 32, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 27, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (cmpR16R16Effect (π.pc code 82) 3 6 7) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 7] []) (.flag .ZF)) #v[6, 7]
    (.letOp (n := 56) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (cmpR16R16Effect (π.pc code 82) 3 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[6, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 27, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 26, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 79) (movzxR32R8Effect (π.pc code 79) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (movzxR32R8Effect (π.pc code 79) 3 0 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 80) (movzxR32R8Effect (π.pc code 80) 4 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (movzxR32R8Effect (π.pc code 80) 4 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 35, RegMap.args [(0, 55), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 73) (movzxR32R16Effect (π.pc code 73) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (movzxR32R16Effect (π.pc code 73) 3 7 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 74) (shrR32Effect (π.pc code 74) 3 7 8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (shrR32Effect (π.pc code 74) 3 7 8) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 75) (movzxR32R16Effect (π.pc code 75) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 60) (.exec (π.pc code 75) (fun s => s.RIP = (π.pc code 75)) (movzxR32R16Effect (π.pc code 75) 3 0 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 61) (.out (π.pc code 76) (shrR32Effect (π.pc code 76) 3 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (shrR32Effect (π.pc code 76) 3 0 8) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 77) (cmpR16R16Effect (π.pc code 77) 3 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[61, 57]
    (.letOp (n := 64) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (cmpR16R16Effect (π.pc code 77) 3 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[61, 57]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 32, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 24, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 71) (cmpR8R8Effect (π.pc code 71) 3 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (cmpR8R8Effect (π.pc code 71) 3 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (shrR32Effect (π.pc code 67) 3 7 16) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (shrR32Effect (π.pc code 67) 3 7 16) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 68) (shrR32Effect (π.pc code 68) 3 0 16) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 68) (fun s => s.RIP = (π.pc code 68)) (shrR32Effect (π.pc code 68) 3 0 16) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 69) (cmpR32R32Effect (π.pc code 69) 2 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (cmpR32R32Effect (π.pc code 69) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[57, 55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 32, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 22, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (cmpR16R16Effect (π.pc code 65) 3 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (cmpR16R16Effect (π.pc code 65) 3 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (shrR64Effect (π.pc code 61) 4 7 32) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (shrR64Effect (π.pc code 61) 4 7 32) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 62) (shrR64Effect (π.pc code 62) 4 0 32) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (shrR64Effect (π.pc code 62) 4 0 32) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 63) (cmpR64R64Effect (π.pc code 63) 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (cmpR64R64Effect (π.pc code 63) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[57, 55]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 32, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 20, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (cmpR32R32Effect (π.pc code 59) 2 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[0, 7]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (cmpR32R32Effect (π.pc code 59) 2 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 56) (subR32R32Effect (π.pc code 56) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 2] []) (.reg (.gpr 1))) #v[1, 2]
    (.letOp (n := 56) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (subR32R32Effect (π.pc code 56) 2 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 57) (.out (π.pc code 57) (movR32R32Effect (π.pc code 57) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (movR32R32Effect (π.pc code 57) 2 0 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 58) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 60) (.out (π.pc code 58) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 58) (ForAllInputs (DataRetPre (π.pc code 58))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 57), (1, 55), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62) (some ⟨59, by decide⟩)))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (movzxR32M8Effect (π.pc code 52) 3 1 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 52) (ForAllInputs (DataLoadPre (π.pc code 52) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 52) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 52) 3 1 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 53) (movzxR32M8Effect (π.pc code 53) 3 2 (.base 2 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 53) (ForAllInputs (DataLoadPre (π.pc code 53) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 53) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 53) 3 2 (.base 2 .none)) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 54) (cmpR8R8Effect (π.pc code 54) 2 1 2) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 2] []) (.flag .ZF)) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (cmpR8R8Effect (π.pc code 54) 2 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[55, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 36, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (xorR32R32Effect (π.pc code 49) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (xorR32R32Effect (π.pc code 49) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 50) (testR8Imm8LowEffect (π.pc code 50) 1 0x1) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (testR8Imm8LowEffect (π.pc code 50) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 36, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 16, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movR64R64Effect (π.pc code 48) 2 10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR64R64Effect (π.pc code 48) 2 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.terminate (.br ⟨.local 15, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (addR64Imm8Effect (π.pc code 45) 11 0x2) (EffectPart.reads (.reg (.gpr 11)) [.gpr 11] []) (.reg (.gpr 11))) #v[11]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (addR64Imm8Effect (π.pc code 45) 11 0x2) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 57) (.out (π.pc code 46) (cmpR64R64Effect (π.pc code 46) 9 11) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 11] []) (.flag .ZF)) #v[9, 55]
    (.letOp (n := 58) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (cmpR64R64Effect (π.pc code 46) 9 11) (Reg.operands [.gpr 9, .gpr 11] [])) #v[9, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (movzxR32M16Effect (π.pc code 41) 5 8 (.sib 0 (some 11) 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0, .gpr 11] []) (.reg (.gpr 8))) #v[0, 11]
    (.letOp (n := 56) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.sib 0 (some 11) 0 .none) s ((π.pc code 41) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 41) 5 8 (.sib 0 (some 11) 0 .none)) (Reg.operands [.gpr 0, .gpr 11] [])) #v[0, 11]
    (.letOp (n := 57) (.out (π.pc code 42) (movzxR32M16Effect (π.pc code 42) 5 7 (.sib 2 (some 11) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2, .gpr 11] []) (.reg (.gpr 7))) #v[2, 11]
    (.letOp (n := 58) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.sib 2 (some 11) 0 .none) s ((π.pc code 42) + BitVec.ofNat 64 5)) 2)) (movzxR32M16Effect (π.pc code 42) 5 7 (.sib 2 (some 11) 0 .none)) (Reg.operands [.gpr 2, .gpr 11] [])) #v[2, 11]
    (.letOp (n := 59) (.out (π.pc code 43) (cmpR16R16Effect (π.pc code 43) 4 8 7) (EffectPart.reads (.flag .ZF) [.gpr 8, .gpr 7] []) (.flag .ZF)) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (cmpR16R16Effect (π.pc code 43) 4 8 7) (Reg.operands [.gpr 8, .gpr 7] [])) #v[55, 57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (addR64R64Effect (π.pc code 37) 6 9) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 9] []) (.reg (.gpr 6))) #v[6, 9]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (addR64R64Effect (π.pc code 37) 6 9) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 9]
    (.letOp (n := 57) (.out (π.pc code 38) (leaR64Effect (π.pc code 38) 10 (.sib 2 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2, .gpr 9] []) (.reg (.gpr 10))) #v[2, 9]
    (.letOp (n := 58) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (leaR64Effect (π.pc code 38) 10 (.sib 2 (some 9) 0 .none)) (Reg.operands [.gpr 2, .gpr 9] [])) #v[2, 9]
    (.letOp (n := 59) (.out (π.pc code 39) (xorR32R32Effect (π.pc code 39) 3 11 11) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (xorR32R32Effect (π.pc code 39) 3 11 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (fun _ => nopEffect (π.pc code 40) 14) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (9, 9), (10, 57), (11, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (movR32R32Effect (π.pc code 34) 3 9 1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 1] []) (.reg (.gpr 9))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR32R32Effect (π.pc code 34) 3 9 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 35) (andR32Imm8Effect (π.pc code 35) 4 9 0x2) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 35) (andR32Imm8Effect (π.pc code 35) 4 9 0x2) (EffectPart.reads (.flag .ZF) [.gpr 9] []) (.flag .ZF)) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (andR32Imm8Effect (π.pc code 35) 4 9 0x2) (Reg.operands [.gpr 9] [])) #v[55]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movR64R64Effect (π.pc code 32) 2 10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR64R64Effect (π.pc code 32) 2 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (addR64Imm8Effect (π.pc code 29) 11 0x4) (EffectPart.reads (.reg (.gpr 11)) [.gpr 11] []) (.reg (.gpr 11))) #v[11]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (addR64Imm8Effect (π.pc code 29) 11 0x4) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 57) (.out (π.pc code 30) (cmpR64R64Effect (π.pc code 30) 9 11) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 11] []) (.flag .ZF)) #v[9, 55]
    (.letOp (n := 58) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (cmpR64R64Effect (π.pc code 30) 9 11) (Reg.operands [.gpr 9, .gpr 11] [])) #v[9, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR32M32Effect (π.pc code 25) 6 (.sib 8 (some 11) 0 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 8, .gpr 11] []) (.reg (.gpr 6))) #v[8, 11]
    (.letOp (n := 56) (.exec (π.pc code 25) (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.sib 8 (some 11) 0 .none) s ((π.pc code 25) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 25) 6 (.sib 8 (some 11) 0 .none)) (Reg.operands [.gpr 8, .gpr 11] [])) #v[8, 11]
    (.letOp (n := 57) (.out (π.pc code 26) (movR32M32Effect (π.pc code 26) 7 (.sib 2 (some 11) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2, .gpr 11] []) (.reg (.gpr 7))) #v[2, 11]
    (.letOp (n := 58) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.sib 2 (some 11) 0 .none) s ((π.pc code 26) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 26) 7 (.sib 2 (some 11) 0 .none)) (Reg.operands [.gpr 2, .gpr 11] [])) #v[2, 11]
    (.letOp (n := 59) (.out (π.pc code 27) (cmpR32R32Effect (π.pc code 27) 2 6 7) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 7] []) (.flag .ZF)) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (cmpR32R32Effect (π.pc code 27) 2 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[55, 57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (leaR64Effect (π.pc code 22) 10 (.sib 2 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2, .gpr 9] []) (.reg (.gpr 10))) #v[2, 9]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (leaR64Effect (π.pc code 22) 10 (.sib 2 (some 9) 0 .none)) (Reg.operands [.gpr 2, .gpr 9] [])) #v[2, 9]
    (.letOp (n := 57) (.out (π.pc code 23) (xorR32R32Effect (π.pc code 23) 3 11 11) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (xorR32R32Effect (π.pc code 23) 3 11 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (fun _ => nopEffect (π.pc code 24) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 55), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR32R32Effect (π.pc code 17) 3 9 1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 1] []) (.reg (.gpr 9))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR32R32Effect (π.pc code 17) 3 9 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 18) (andR32Imm8Effect (π.pc code 18) 4 9 0x4) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (andR32Imm8Effect (π.pc code 18) 4 9 0x4) (Reg.operands [.gpr 9] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 19) (leaR64Effect (π.pc code 19) 0 (.sib 6 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 9] []) (.reg (.gpr 0))) #v[6, 57]
    (.letOp (n := 60) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (leaR64Effect (π.pc code 19) 0 (.sib 6 (some 9) 0 .none)) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 57]
    (.letOp (n := 61) (.out (π.pc code 20) (testR64R64Effect (π.pc code 20) 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (testR64R64Effect (π.pc code 20) 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[57, 57]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 10, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 6, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR64R64Effect (π.pc code 15) 2 10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64R64Effect (π.pc code 15) 2 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 6 8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 8] []) (.reg (.gpr 6))) #v[8]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 6 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 5, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (addR64Imm8Effect (π.pc code 12) 11 0x8) (EffectPart.reads (.reg (.gpr 11)) [.gpr 11] []) (.reg (.gpr 11))) #v[11]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (addR64Imm8Effect (π.pc code 12) 11 0x8) (Reg.operands [.gpr 11] [])) #v[11]
    (.letOp (n := 57) (.out (π.pc code 13) (cmpR64R64Effect (π.pc code 13) 9 11) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 11] []) (.flag .ZF)) #v[9, 55]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (cmpR64R64Effect (π.pc code 13) 9 11) (Reg.operands [.gpr 9, .gpr 11] [])) #v[9, 55]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 2, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 55), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64M64Effect (π.pc code 8) 0 (.sib 6 (some 11) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6, .gpr 11] []) (.reg (.gpr 0))) #v[6, 11]
    (.letOp (n := 56) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.sib 6 (some 11) 0 .none) s ((π.pc code 8) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 8) 0 (.sib 6 (some 11) 0 .none)) (Reg.operands [.gpr 6, .gpr 11] [])) #v[6, 11]
    (.letOp (n := 57) (.out (π.pc code 9) (movR64M64Effect (π.pc code 9) 7 (.sib 2 (some 11) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2, .gpr 11] []) (.reg (.gpr 7))) #v[2, 11]
    (.letOp (n := 58) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.sib 2 (some 11) 0 .none) s ((π.pc code 9) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 9) 7 (.sib 2 (some 11) 0 .none)) (Reg.operands [.gpr 2, .gpr 11] [])) #v[2, 11]
    (.letOp (n := 59) (.out (π.pc code 10) (cmpR64R64Effect (π.pc code 10) 0 7) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 7] []) (.flag .ZF)) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (cmpR64R64Effect (π.pc code 10) 0 7) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 18, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (leaR64Effect (π.pc code 5) 10 (.sib 2 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2, .gpr 9] []) (.reg (.gpr 10))) #v[2, 9]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (leaR64Effect (π.pc code 5) 10 (.sib 2 (some 9) 0 .none)) (Reg.operands [.gpr 2, .gpr 9] [])) #v[2, 9]
    (.letOp (n := 57) (.out (π.pc code 6) (xorR32R32Effect (π.pc code 6) 3 11 11) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (xorR32R32Effect (π.pc code 6) 3 11 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (fun _ => nopEffect (π.pc code 7) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 55), (11, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32R32Effect (π.pc code 0) 3 9 1) (EffectPart.reads (.reg (.gpr 9)) [.gpr 1] []) (.reg (.gpr 9))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR32R32Effect (π.pc code 0) 3 9 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 1) (andR32Imm8Effect (π.pc code 1) 4 9 0x18) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9] []) (.reg (.gpr 9))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (andR32Imm8Effect (π.pc code 1) 4 9 0x18) (Reg.operands [.gpr 9] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 2) (leaR64Effect (π.pc code 2) 8 (.sib 6 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 6, .gpr 9] []) (.reg (.gpr 8))) #v[6, 57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (leaR64Effect (π.pc code 2) 8 (.sib 6 (some 9) 0 .none)) (Reg.operands [.gpr 6, .gpr 9] [])) #v[6, 57]
    (.letOp (n := 61) (.out (π.pc code 3) (testR64R64Effect (π.pc code 3) 9 9) (EffectPart.reads (.flag .ZF) [.gpr 9, .gpr 9] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (testR64R64Effect (π.pc code 3) 9 9) (Reg.operands [.gpr 9, .gpr 9] [])) #v[57, 57]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 5, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 57), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 57), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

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

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_406820", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x406820 : Nat := 0
noncomputable abbrev block_0x406830 : Nat := 1
noncomputable abbrev block_0x406840 : Nat := 2
noncomputable abbrev block_0x406851 : Nat := 3
noncomputable abbrev block_0x40685a : Nat := 4
noncomputable abbrev block_0x406860 : Nat := 5
noncomputable abbrev block_0x406870 : Nat := 6
noncomputable abbrev block_0x406880 : Nat := 7
noncomputable abbrev block_0x406890 : Nat := 8
noncomputable abbrev block_0x406899 : Nat := 9
noncomputable abbrev block_0x40689f : Nat := 10
noncomputable abbrev block_0x4068a8 : Nat := 11
noncomputable abbrev block_0x4068c0 : Nat := 12
noncomputable abbrev block_0x4068d4 : Nat := 13
noncomputable abbrev block_0x4068dd : Nat := 14
noncomputable abbrev block_0x4068e0 : Nat := 15
noncomputable abbrev block_0x4068eb : Nat := 16
noncomputable abbrev block_0x4068f9 : Nat := 17
noncomputable abbrev block_0x4068fe : Nat := 18
noncomputable abbrev block_0x406902 : Nat := 19
noncomputable abbrev block_0x40690f : Nat := 20
noncomputable abbrev block_0x406914 : Nat := 21
noncomputable abbrev block_0x40691e : Nat := 22
noncomputable abbrev block_0x406923 : Nat := 23
noncomputable abbrev block_0x406934 : Nat := 24
noncomputable abbrev block_0x40693d : Nat := 25
noncomputable abbrev block_0x406942 : Nat := 26
noncomputable abbrev block_0x40694c : Nat := 27
noncomputable abbrev block_0x406951 : Nat := 28
noncomputable abbrev block_0x406962 : Nat := 29
noncomputable abbrev block_0x406968 : Nat := 30
noncomputable abbrev block_0x40696d : Nat := 31
noncomputable abbrev block_0x406981 : Nat := 32
noncomputable abbrev block_0x406984 : Nat := 33
noncomputable abbrev block_0x406988 : Nat := 34
noncomputable abbrev block_0x40698c : Nat := 35
noncomputable abbrev block_0x40698e : Nat := 36

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 37 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 37 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_406820
