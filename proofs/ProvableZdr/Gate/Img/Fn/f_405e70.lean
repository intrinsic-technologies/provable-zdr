/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bswap
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Jmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Rol
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_405e70

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x41, 0x56, 0x53, 0x48, 0x83, 0xEC, 0x10, 0x48, 0x8B, 0x46, 0x08, 0x48, 0x8B, 0x4E,
    0x10, 0x48, 0x39, 0xC1, 0x0F, 0x83, 0x94, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x16, 0x44, 0x0F, 0xB6,
    0x04, 0x0A, 0x4C, 0x8D, 0x49, 0x01, 0x4C, 0x89, 0x4E, 0x10, 0x44, 0x89, 0xC3, 0xC1, 0xEB, 0x05,
    0x41, 0x83, 0xE0, 0x1F, 0x83, 0xFB, 0x07, 0x74, 0x1C, 0x83, 0xFB, 0x06, 0x0F, 0x84, 0x2B, 0x01,
    0x00, 0x00, 0x41, 0x80, 0xF8, 0x18, 0x73, 0x28, 0x41, 0x0F, 0xB6, 0xC0, 0x88, 0x5F, 0x08, 0x48,
    0x89, 0x47, 0x10, 0xEB, 0x14, 0x41, 0x8D, 0x40, 0xEC, 0x3C, 0x03, 0x0F, 0x83, 0x0C, 0x01, 0x00,
    0x00, 0xC6, 0x47, 0x08, 0x07, 0x4C, 0x89, 0x47, 0x10, 0x31, 0xC0, 0xE9, 0x03, 0x01, 0x00, 0x00,
    0x45, 0x0F, 0xB6, 0xC0, 0x41, 0x83, 0xC0, 0xE8, 0x41, 0x83, 0xF8, 0x03, 0x0F, 0x87, 0xEB, 0x00,
    0x00, 0x00, 0x42, 0xFF, 0x24, 0xC5, 0xA8, 0x70, 0x40, 0x00, 0x49, 0x39, 0xC1, 0x73, 0x1F, 0x0F,
    0xB6, 0x44, 0x0A, 0x01, 0x48, 0x83, 0xC1, 0x02, 0x48, 0x89, 0x4E, 0x10, 0x48, 0x83, 0xF8, 0x17,
    0x77, 0xAA, 0x80, 0x7E, 0x18, 0x00, 0x0F, 0x85, 0xC1, 0x00, 0x00, 0x00, 0xEB, 0x9E, 0xC6, 0x47,
    0x01, 0x01, 0xE9, 0xBA, 0x00, 0x00, 0x00, 0x49, 0x89, 0xFF, 0x48, 0x89, 0xE7, 0xBA, 0x04, 0x00,
    0x00, 0x00, 0x49, 0x89, 0xF6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x04, 0x24, 0x48, 0x85,
    0xC0, 0x0F, 0x84, 0xA8, 0x00, 0x00, 0x00, 0x48, 0x83, 0x7C, 0x24, 0x08, 0x04, 0x0F, 0x85, 0xAA,
    0x00, 0x00, 0x00, 0x4C, 0x89, 0xFF, 0x8B, 0x00, 0x0F, 0xC8, 0x3D, 0x00, 0x00, 0x01, 0x00, 0xEB,
    0x6F, 0x49, 0x89, 0xFF, 0x48, 0x89, 0xE7, 0xBA, 0x08, 0x00, 0x00, 0x00, 0x49, 0x89, 0xF6, 0xE8,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x04, 0x24, 0x48, 0x85, 0xC0, 0x74, 0x72, 0x48, 0x83, 0x7C,
    0x24, 0x08, 0x08, 0x75, 0x78, 0x4C, 0x89, 0xFF, 0x48, 0x8B, 0x00, 0x48, 0x0F, 0xC8, 0x48, 0x89,
    0xC1, 0x48, 0xC1, 0xE9, 0x20, 0x0F, 0x94, 0xC1, 0xEB, 0x39, 0x49, 0x89, 0xFF, 0x48, 0x89, 0xE7,
    0xBA, 0x02, 0x00, 0x00, 0x00, 0x49, 0x89, 0xF6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x04,
    0x24, 0x48, 0x85, 0xC0, 0x74, 0x39, 0x48, 0x83, 0x7C, 0x24, 0x08, 0x02, 0x75, 0x3F, 0x4C, 0x89,
    0xFF, 0x0F, 0xB7, 0x00, 0x66, 0xC1, 0xC0, 0x08, 0x0F, 0xB7, 0xC0, 0x3D, 0x00, 0x01, 0x00, 0x00,
    0x0F, 0x92, 0xC1, 0x41, 0x84, 0x4E, 0x18, 0x0F, 0x84, 0xDF, 0xFE, 0xFF, 0xFF, 0xC6, 0x47, 0x01,
    0x02, 0xB0, 0x01, 0x88, 0x07, 0x48, 0x83, 0xC4, 0x10, 0x5B, 0x41, 0x5E, 0x41, 0x5F, 0xC3, 0x0F,
    0xB6, 0x44, 0x24, 0x08, 0x4C, 0x89, 0xFF, 0x41, 0x88, 0x47, 0x01, 0xEB, 0xE4, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 2), (0x2, 2), (0x4, 1), (0x5, 4), (0x9, 4), (0xd, 4), (0x11, 3), (0x14, 6),
    (0x1a, 3), (0x1d, 5), (0x22, 4), (0x26, 4), (0x2a, 3), (0x2d, 3), (0x30, 4), (0x34, 3),
    (0x37, 2), (0x39, 3), (0x3c, 6), (0x42, 4), (0x46, 2), (0x48, 4), (0x4c, 3), (0x4f, 4),
    (0x53, 2), (0x55, 4), (0x59, 2), (0x5b, 6), (0x61, 4), (0x65, 4), (0x69, 2), (0x6b, 5),
    (0x70, 4), (0x74, 4), (0x78, 4), (0x7c, 6), (0x82, 8), (0x8a, 3), (0x8d, 2), (0x8f, 5),
    (0x94, 4), (0x98, 4), (0x9c, 4), (0xa0, 2), (0xa2, 4), (0xa6, 6), (0xac, 2), (0xae, 4),
    (0xb2, 5), (0xb7, 3), (0xba, 3), (0xbd, 5), (0xc2, 3), (0xc5, 5), (0xca, 4), (0xce, 3),
    (0xd1, 6), (0xd7, 6), (0xdd, 6), (0xe3, 3), (0xe6, 2), (0xe8, 2), (0xea, 5), (0xef, 2),
    (0xf1, 3), (0xf4, 3), (0xf7, 5), (0xfc, 3), (0xff, 5), (0x104, 4), (0x108, 3), (0x10b, 2),
    (0x10d, 6), (0x113, 2), (0x115, 3), (0x118, 3), (0x11b, 3), (0x11e, 3), (0x121, 4), (0x125, 3),
    (0x128, 2), (0x12a, 3), (0x12d, 3), (0x130, 5), (0x135, 3), (0x138, 5), (0x13d, 4), (0x141, 3),
    (0x144, 2), (0x146, 6), (0x14c, 2), (0x14e, 3), (0x151, 3), (0x154, 4), (0x158, 3), (0x15b, 5),
    (0x160, 3), (0x163, 4), (0x167, 6), (0x16d, 4), (0x171, 2), (0x173, 2), (0x175, 4), (0x179, 1),
    (0x17a, 2), (0x17c, 2), (0x17e, 1), (0x17f, 5), (0x184, 3), (0x187, 4), (0x18b, 2), (0x18d, 5),
    (0x192, 10)]
  relocs := [⟨0xc6, .plt32, "f_406010", (-4)⟩, ⟨0x100, .plt32, "f_406010", (-4)⟩,
    ⟨0x139, .plt32, "f_406010", (-4)⟩, ⟨0x18e, .plt32, "f_405e60", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x5 (.node 0x14 (.node 0x34 (.node 0x6b
    (.node 0xef .nil .nil) (.node 0x15b .nil .nil)) (.node 0xae (.node 0x125 .nil .nil)
    (.node 0x18d .nil .nil))) (.node 0x4f (.node 0x8f (.node 0x10b .nil .nil)
    (.node 0x179 .nil .nil)) (.node 0xce (.node 0x141 .nil .nil) .nil))) (.node 0x26 (.node 0x42
    (.node 0x7c (.node 0xfc .nil .nil) (.node 0x16d .nil .nil)) (.node 0xbd
    (.node 0x130 .nil .nil) .nil)) (.node 0x5b (.node 0xa0 (.node 0x118 .nil .nil)
    (.node 0x17f .nil .nil)) (.node 0xe3 (.node 0x14e .nil .nil) .nil)))) (.node 0xd (.node 0x1d
    (.node 0x39 (.node 0x74 (.node 0xf4 .nil .nil) (.node 0x163 .nil .nil)) (.node 0xb7
    (.node 0x12a .nil .nil) .nil)) (.node 0x55 (.node 0x98 (.node 0x113 .nil .nil)
    (.node 0x17c .nil .nil)) (.node 0xd7 (.node 0x146 .nil .nil) .nil))) (.node 0x2d (.node 0x48
    (.node 0x8a (.node 0x104 .nil .nil) (.node 0x173 .nil .nil)) (.node 0xc5
    (.node 0x138 .nil .nil) .nil)) (.node 0x65 (.node 0xa6 (.node 0x11e .nil .nil)
    (.node 0x187 .nil .nil)) (.node 0xe8 (.node 0x154 .nil .nil) .nil))))) (.node 0x4 (.node 0x9
    (.node 0x1a (.node 0x37 (.node 0x70 (.node 0xf1 .nil .nil) (.node 0x160 .nil .nil))
    (.node 0xb2 (.node 0x128 .nil .nil) (.node 0x192 .nil .nil))) (.node 0x53 (.node 0x94
    (.node 0x10d .nil .nil) (.node 0x17a .nil .nil)) (.node 0xd1 (.node 0x144 .nil .nil) .nil)))
    (.node 0x2a (.node 0x46 (.node 0x82 (.node 0xff .nil .nil) (.node 0x171 .nil .nil))
    (.node 0xc2 (.node 0x135 .nil .nil) .nil)) (.node 0x61 (.node 0xa2 (.node 0x11b .nil .nil)
    (.node 0x184 .nil .nil)) (.node 0xe6 (.node 0x151 .nil .nil) .nil)))) (.node 0x11 (.node 0x22
    (.node 0x3c (.node 0x78 (.node 0xf7 .nil .nil) (.node 0x167 .nil .nil)) (.node 0xba
    (.node 0x12d .nil .nil) .nil)) (.node 0x59 (.node 0x9c (.node 0x115 .nil .nil)
    (.node 0x17e .nil .nil)) (.node 0xdd (.node 0x14c .nil .nil) .nil))) (.node 0x30 (.node 0x4c
    (.node 0x8d (.node 0x108 .nil .nil) (.node 0x175 .nil .nil)) (.node 0xca
    (.node 0x13d .nil .nil) .nil)) (.node 0x69 (.node 0xac (.node 0x121 .nil .nil)
    (.node 0x18b .nil .nil)) (.node 0xea (.node 0x158 .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0x8 (.node 0x13 (.node 0x1c (.node 0x2f (.node 0x64 .nil .nil) .nil)
    (.node 0x4a .nil .nil)) (.node 0x25 (.node 0x3b (.node 0x70 .nil .nil) .nil)
    (.node 0x5b .nil .nil))) (.node 0x16 (.node 0x20 (.node 0x36 (.node 0x6b .nil .nil) .nil)
    (.node 0x56 .nil .nil)) (.node 0x2c (.node 0x45 .nil .nil) (.node 0x61 .nil .nil))))
    (.node 0x11 (.node 0x15 (.node 0x1e (.node 0x31 (.node 0x65 .nil .nil) .nil)
    (.node 0x51 .nil .nil)) (.node 0x27 (.node 0x40 .nil .nil) (.node 0x60 .nil .nil)))
    (.node 0x19 (.node 0x24 (.node 0x39 (.node 0x6f .nil .nil) .nil) (.node 0x59 .nil .nil))
    (.node 0x2e (.node 0x48 .nil .nil) (.node 0x63 .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 1, 2, 2, 2, 2, 1] (.node [2, 1] (.node [1, 1]
    (.node [1, 0] (.node [2] .nil .nil) .nil) (.node [2, 2, 2, 2, 3, 2, 0] .nil .nil))
    (.node [2, 1] (.node [2, 2, 2, 2, 0] (.node [1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2] .nil .nil))) (.node [1, 1, 0] (.node [2, 2, 3, 1] (.node [2, 2, 1]
    (.node [2, 2, 1, 0] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil)) (.node [2, 1]
    (.node [2, 2, 1] .nil .nil) (.node [2, 1] .nil .nil)))) (.node [2, 1] (.node [2] (.node [2, 0]
    (.node [2, 2, 2, 2, 3] (.node [1, 2, 3, 3, 3, 3] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 3] .nil .nil)) (.node [2, 2, 1, 3, 1] (.node [2, 2, 2, 2, 3] .nil .nil)
    (.node [2] .nil .nil))) (.node [2, 2, 1] (.node [2] (.node [2, 1] (.node [3] .nil .nil) .nil)
    (.node [2, 1] .nil .nil)) (.node [0] (.node [2, 1] .nil .nil) (.node [1] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0fffc (.node 0x6c00807fc03cf3 (.node 0x6c00807fc03fff (.node 0x6c00807fc03ff6
    (.node 0x6c00807fc03ff7 (.node 0x6c00807fc03ff7 .nil .nil) .nil)
    (.node 0x6c00807fc0ff7d .nil .nil)) (.node 0x6c00807fc03fff (.node 0x6c00807fc0ff7f
    (.node 0x0 .nil .nil) .nil) (.node 0x6c00807fc0ff7f .nil .nil))) (.node 0x6c00807fc03fff
    (.node 0x6c00807fc03fff (.node 0x6c00807fc0fffe (.node 0x6c00807fc0bf76 .nil .nil) .nil)
    (.node 0x6c00807fc0fffe .nil .nil)) (.node 0x6c00807fc03fff (.node 0x6c00807fc0fffe .nil .nil)
    (.node 0x6c00807fc07fff .nil .nil)))) (.node 0x6c00807fc03fff (.node 0x6c00807fc03ffe
    (.node 0x6c00807fc03ff6 (.node 0x6c00807fc03ffb (.node 0x6c00807fc03ff7 .nil .nil) .nil)
    (.node 0x6c00807fc03ffb .nil .nil)) (.node 0x6c00807fc03ffe (.node 0x6c00807fc03ffb .nil .nil)
    (.node 0x6c00807fc17fff .nil .nil))) (.node 0x6c00807fc03ff6 (.node 0x6c00807fc03fff
    (.node 0x6c00807fc0ffff (.node 0x6c00807fc0ffff .nil .nil) .nil)
    (.node 0x6c00807fc0ffff .nil .nil)) (.node 0x6c00807fc03fff (.node 0x6c00807fc0ffff .nil .nil)
    (.node 0x6c00807fc03ff7 .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b35 (π : Placement) : Body LinuxUser.KernelData :=
  cutBlock (π.pc code 112)

@[cfg_block] noncomputable def b34 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 111) (callEffect (fun _ => (π.sym "f_405e60")) (π.pc code 112)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 111) (ForAllInputs (DataPushPre (π.pc code 111))) (callEffect (fun _ => (π.sym "f_405e60")) (π.pc code 112)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 112⟩) #v[]
    (.terminate (.call ⟨.fn "f_405e60", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 35, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 107) (movzxR32M8Effect (π.pc code 107) 5 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 107) (ForAllInputs (DataLoadPre (π.pc code 107) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 107) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 107) 5 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 108) (movR64R64Effect (π.pc code 108) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 108) (fun s => s.RIP = (π.pc code 108)) (movR64R64Effect (π.pc code 108) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.exec (π.pc code 109) (ForAllInputs (DataStorePre (π.pc code 109) (fun s => AddrMode.addr (.base 15 (.d8 0x1)) s ((π.pc code 109) + BitVec.ofNat 64 4)) 1)) (movM8R8Effect (π.pc code 109) 4 0 (.base 15 (.d8 0x1))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 101) (ForAllInputs (DataStorePre (π.pc code 101) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 101) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 101) 2 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.letOp (n := 56) (.out (π.pc code 102) (addR64Imm8Effect (π.pc code 102) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (addR64Imm8Effect (π.pc code 102) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 103) (popR64Effect (π.pc code 103) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 103) (popR64Effect (π.pc code 103) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 103) (ForAllInputs (DataPopPre (π.pc code 103))) (popR64Effect (π.pc code 103) 1 3) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 104) (popR64Effect (π.pc code 104) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 104) (popR64Effect (π.pc code 104) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 104) (ForAllInputs (DataPopPre (π.pc code 104))) (popR64Effect (π.pc code 104) 2 14) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 105) (popR64Effect (π.pc code 105) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[62]
    (.letOp (n := 65) (.out (π.pc code 105) (popR64Effect (π.pc code 105) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 105) (ForAllInputs (DataPopPre (π.pc code 105))) (popR64Effect (π.pc code 105) 2 15) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 67) (.out (π.pc code 106) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[65]
    (.letOp (n := 68) (.out (π.pc code 106) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 106) (ForAllInputs (DataRetPre (π.pc code 106))) (retEffect) (Reg.operands [.gpr 4] [])) #v[65]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 58), (4, 68), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70) (some ⟨67, by decide⟩)))))))))))))))))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 100) (movR8Imm8Effect (π.pc code 100) 2 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 100) (fun s => s.RIP = (π.pc code 100)) (movR8Imm8Effect (π.pc code 100) 2 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 99) (ForAllInputs (DataStorePre (π.pc code 99) (fun s => AddrMode.addr (.base 7 (.d8 0x1)) s ((π.pc code 99) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 99) (.base 7 (.d8 0x1)) 0x2) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 97) (testMREffect (π.pc code 97) 4 8 1 (.base 14 (.d8 0x18))) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 14] []) (.flag .ZF)) #v[1, 14]
    (.letOp (n := 56) (.exec (π.pc code 97) (ForAllInputs (DataLoadPre (π.pc code 97) (fun s => AddrMode.addr (.base 14 (.d8 0x18)) s ((π.pc code 97) + BitVec.ofNat 64 4)) 1)) (testMREffect (π.pc code 97) 4 8 1 (.base 14 (.d8 0x18))) (Reg.operands [.gpr 1, .gpr 14] [])) #v[1, 14]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 96) (atFlags (condHolds 2) (setccR8Effect (π.pc code 96) 3 1)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 1))) #v[1, 16]
    (.letOp (n := 56) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (atFlags (condHolds 2) (setccR8Effect (π.pc code 96) 3 1)) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[1, 16]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (16, 16), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 91) (movR64R64Effect (π.pc code 91) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (movR64R64Effect (π.pc code 91) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 92) (movzxR32M16Effect (π.pc code 92) 3 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 92) (ForAllInputs (DataLoadPre (π.pc code 92) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 92) + BitVec.ofNat 64 3)) 2)) (movzxR32M16Effect (π.pc code 92) 3 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 93) (rolR16Effect (π.pc code 93) 4 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (rolR16Effect (π.pc code 93) 4 0 8) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 94) (movzxR32R16Effect (π.pc code 94) 3 0 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (movzxR32R16Effect (π.pc code 94) 3 0 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 95) (cmpEaxImm32Effect (π.pc code 95) 0x100) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (cmpEaxImm32Effect (π.pc code 95) 0x100) (Reg.operands [.gpr 0] [])) #v[61]
    (.terminate (.br ⟨.local 28, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (cmpMImm8Effect (π.pc code 89) 6 64 (.sib 4 none 0 (.d8 0x8)) 0x2) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 89) (ForAllInputs (DataLoadPre (π.pc code 89) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 89) + BitVec.ofNat 64 6)) 8)) (cmpMImm8Effect (π.pc code 89) 6 64 (.sib 4 none 0 (.d8 0x8)) 0x2) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 27, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 86) (movR64M64Effect (π.pc code 86) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 86) (ForAllInputs (DataLoadPre (π.pc code 86) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 86) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 86) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 87) (testR64R64Effect (π.pc code 87) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (testR64R64Effect (π.pc code 87) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 33, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 26, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 81) (movR64R64Effect (π.pc code 81) 15 7) (EffectPart.reads (.reg (.gpr 15)) [.gpr 7] []) (.reg (.gpr 15))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 81) (fun s => s.RIP = (π.pc code 81)) (movR64R64Effect (π.pc code 81) 15 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 82) (movR64R64Effect (π.pc code 82) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (movR64R64Effect (π.pc code 82) 7 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 83) (movR32Imm32Effect (π.pc code 83) 5 2 0x2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movR32Imm32Effect (π.pc code 83) 5 2 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 84) (movR64R64Effect (π.pc code 84) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR64R64Effect (π.pc code 84) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 63) (.out (π.pc code 85) (callEffect (fun _ => (π.sym "f_406010")) (π.pc code 86)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 85) (ForAllInputs (DataPushPre (π.pc code 85))) (callEffect (fun _ => (π.sym "f_406010")) (π.pc code 86)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 86⟩) #v[]
    (.terminate (.call ⟨.fn "f_406010", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 63), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 25, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (movR64R64Effect (π.pc code 74) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (movR64R64Effect (π.pc code 74) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 75) (movR64M64Effect (π.pc code 75) 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 75) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 75) 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 76) (bswapR64Effect (π.pc code 76) 3 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (bswapR64Effect (π.pc code 76) 3 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 77) (movR64R64Effect (π.pc code 77) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 77) (fun s => s.RIP = (π.pc code 77)) (movR64R64Effect (π.pc code 77) 1 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 78) (shrR64Effect (π.pc code 78) 4 1 32) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 78) (shrR64Effect (π.pc code 78) 4 1 32) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .ZF)) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (shrR64Effect (π.pc code 78) 4 1 32) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 79) (atFlags (condHolds 4) (setccR8Effect (π.pc code 79) 3 1)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 1))) #v[63, 64]
    (.letOp (n := 67) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 79) 3 1)) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[63, 64]
    (.terminate (.br ⟨.local 29, RegMap.args [(0, 59), (1, 66), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (cmpMImm8Effect (π.pc code 72) 6 64 (.sib 4 none 0 (.d8 0x8)) 0x8) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 72) (ForAllInputs (DataLoadPre (π.pc code 72) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 72) + BitVec.ofNat 64 6)) 8)) (cmpMImm8Effect (π.pc code 72) 6 64 (.sib 4 none 0 (.d8 0x8)) 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (movR64M64Effect (π.pc code 69) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 69) (ForAllInputs (DataLoadPre (π.pc code 69) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 69) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 69) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 70) (testR64R64Effect (π.pc code 70) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (testR64R64Effect (π.pc code 70) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 33, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 22, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (movR64R64Effect (π.pc code 64) 15 7) (EffectPart.reads (.reg (.gpr 15)) [.gpr 7] []) (.reg (.gpr 15))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (movR64R64Effect (π.pc code 64) 15 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 65) (movR64R64Effect (π.pc code 65) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (movR64R64Effect (π.pc code 65) 7 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 66) (movR32Imm32Effect (π.pc code 66) 5 2 0x8) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (movR32Imm32Effect (π.pc code 66) 5 2 0x8) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 67) (movR64R64Effect (π.pc code 67) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (movR64R64Effect (π.pc code 67) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 63) (.out (π.pc code 68) (callEffect (fun _ => (π.sym "f_406010")) (π.pc code 69)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 68) (ForAllInputs (DataPushPre (π.pc code 68))) (callEffect (fun _ => (π.sym "f_406010")) (π.pc code 69)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 69⟩) #v[]
    (.terminate (.call ⟨.fn "f_406010", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 63), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 21, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (movR64R64Effect (π.pc code 59) 7 15) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (movR64R64Effect (π.pc code 59) 7 15) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 60) (movR32M32LowEffect (π.pc code 60) 0 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 60) (ForAllInputs (DataLoadPre (π.pc code 60) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 60) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 60) 0 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 61) (bswapR32Effect (π.pc code 61) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (bswapR32Effect (π.pc code 61) 2 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 62) (cmpEaxImm32Effect (π.pc code 62) 0x10000) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (cmpEaxImm32Effect (π.pc code 62) 0x10000) (Reg.operands [.gpr 0] [])) #v[59]
    (.terminate (.br ⟨.local 28, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (cmpMImm8Effect (π.pc code 57) 6 64 (.sib 4 none 0 (.d8 0x8)) 0x4) (EffectPart.reads (.flag .ZF) [.gpr 4] []) (.flag .ZF)) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 57) (ForAllInputs (DataLoadPre (π.pc code 57) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 57) + BitVec.ofNat 64 6)) 8)) (cmpMImm8Effect (π.pc code 57) 6 64 (.sib 4 none 0 (.d8 0x8)) 0x4) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 34, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 54) (movR64M64Effect (π.pc code 54) 0 (.sib 4 none 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 54) (ForAllInputs (DataLoadPre (π.pc code 54) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 54) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 54) 0 (.sib 4 none 0 .none)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 55) (testR64R64Effect (π.pc code 55) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (testR64R64Effect (π.pc code 55) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 33, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 18, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (movR64R64Effect (π.pc code 49) 15 7) (EffectPart.reads (.reg (.gpr 15)) [.gpr 7] []) (.reg (.gpr 15))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movR64R64Effect (π.pc code 49) 15 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 50) (movR64R64Effect (π.pc code 50) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (movR64R64Effect (π.pc code 50) 7 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 51) (movR32Imm32Effect (π.pc code 51) 5 2 0x4) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (movR32Imm32Effect (π.pc code 51) 5 2 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 52) (movR64R64Effect (π.pc code 52) 14 6) (EffectPart.reads (.reg (.gpr 14)) [.gpr 6] []) (.reg (.gpr 14))) #v[6]
    (.letOp (n := 62) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR64R64Effect (π.pc code 52) 14 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 63) (.out (π.pc code 53) (callEffect (fun _ => (π.sym "f_406010")) (π.pc code 54)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 53) (ForAllInputs (DataPushPre (π.pc code 53))) (callEffect (fun _ => (π.sym "f_406010")) (π.pc code 54)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.const ⟨64, π.pc code 54⟩) #v[]
    (.terminate (.call ⟨.fn "f_406010", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 63), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 61), (15, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ { target := .local 17, kept := #v[], arity := rfl, guard := some (Fin.last 65) }))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 47) (ForAllInputs (DataStorePre (π.pc code 47) (fun s => AddrMode.addr (.base 7 (.d8 0x1)) s ((π.pc code 47) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 47) (.base 7 (.d8 0x1)) 0x1) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 31, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b14 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 5, RegMap.args (entryMap (live 14)) 55⟩)

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (cmpM8Imm8Effect (π.pc code 44) 4 (.base 6 (.d8 0x18)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 44) (ForAllInputs (DataLoadPre (π.pc code 44) (fun s => AddrMode.addr (.base 6 (.d8 0x18)) s ((π.pc code 44) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 44) 4 (.base 6 (.d8 0x18)) 0x0) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movzxR32M8Effect (π.pc code 39) 5 0 (.sib 2 (some 1) 0 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 1] []) (.reg (.gpr 0))) #v[2, 1]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.sib 2 (some 1) 0 (.d8 0x1)) s ((π.pc code 39) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 39) 5 0 (.sib 2 (some 1) 0 (.d8 0x1))) (Reg.operands [.gpr 2, .gpr 1] [])) #v[2, 1]
    (.letOp (n := 57) (.out (π.pc code 40) (addR64Imm8Effect (π.pc code 40) 1 0x2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (addR64Imm8Effect (π.pc code 40) 1 0x2) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 41) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 41) 1 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 6] [])) #v[57, 6]
    (.letOp (n := 60) (.out (π.pc code 42) (cmpR64Imm8Effect (π.pc code 42) 0 0x17) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 61) (.out (π.pc code 42) (cmpR64Imm8Effect (π.pc code 42) 0 0x17) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (cmpR64Imm8Effect (π.pc code 42) 0 0x17) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.pure (condOp 7)) #v[60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 5, RegMap.args [(0, 55), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 60), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 13, RegMap.args [(0, 55), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 60), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (cmpR64R64Effect (π.pc code 37) 9 0) (EffectPart.reads (.flag .CF) [.gpr 9, .gpr 0] []) (.flag .CF)) #v[9, 0]
    (.letOp (n := 56) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (cmpR64R64Effect (π.pc code 37) 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[9, 0]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (jmpM64Effect (π.pc code 36) 8 (.abs (some 8) 3 0x4070a8)) (EffectPart.reads (.target) [.gpr 8] []) (.target)) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 36) (ForAllInputs (DataJmpMemPre (π.pc code 36) 8 (.abs (some 8) 3 0x4070a8))) (jmpM64Effect (π.pc code 36) 8 (.abs (some 8) 3 0x4070a8)) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.switchBr ⟨55, by decide⟩ (VM.tableEdges π code [11, 24, 16, 20] (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57)))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movzxR32R8Effect (π.pc code 32) 4 8 8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movzxR32R8Effect (π.pc code 32) 4 8 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 33) (addR32Imm8Effect (π.pc code 33) 4 8 0xe8) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (addR32Imm8Effect (π.pc code 33) 4 8 0xe8) (Reg.operands [.gpr 8] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 34) (cmpR32Imm8Effect (π.pc code 34) 4 8 0x3) (EffectPart.reads (.flag .CF) [.gpr 8] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 34) (cmpR32Imm8Effect (π.pc code 34) 4 8 0x3) (EffectPart.reads (.flag .ZF) [.gpr 8] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (cmpR32Imm8Effect (π.pc code 34) 4 8 0x3) (Reg.operands [.gpr 8] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 7)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (xorR32R32Effect (π.pc code 30) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (xorR32R32Effect (π.pc code 30) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 32, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 28) (ForAllInputs (DataStorePre (π.pc code 28) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 28) + BitVec.ofNat 64 4)) 1)) (movM8Imm8Effect (π.pc code 28) (.base 7 (.d8 0x8)) 0x7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 29) (ForAllInputs (DataStorePre (π.pc code 29) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 29) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 29) 8 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 8, .gpr 7] [])) #v[8, 7]
    (.terminate (.br ⟨.local 8, RegMap.args [(1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (leaR32Effect (π.pc code 25) 4 0 (.base 8 (.d8 0xec))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (leaR32Effect (π.pc code 25) 4 0 (.base 8 (.d8 0xec))) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 26) (cmpAlImm8Effect (π.pc code 26) 0x3) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (cmpAlImm8Effect (π.pc code 26) 0x3) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 30, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 22) (ForAllInputs (DataStorePre (π.pc code 22) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 22) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 22) 3 3 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 3, .gpr 7] [])) #v[3, 7]
    (.letOp (n := 56) (.exec (π.pc code 23) (ForAllInputs (DataStorePre (π.pc code 23) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 23) 0 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[0, 7]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (movzxR32R8Effect (π.pc code 21) 4 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movzxR32R8Effect (π.pc code 21) 4 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (cmpR8Imm8Effect (π.pc code 19) 4 8 0x18) (EffectPart.reads (.flag .CF) [.gpr 8] []) (.flag .CF)) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (cmpR8Imm8Effect (π.pc code 19) 4 8 0x18) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.pure (condOp 3)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (16, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (cmpR32Imm8Effect (π.pc code 17) 3 3 0x6) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (cmpR32Imm8Effect (π.pc code 17) 3 3 0x6) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64M64Effect (π.pc code 8) 2 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 8) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 8) 2 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 9) (movzxR32M8Effect (π.pc code 9) 5 8 (.sib 2 (some 1) 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2, .gpr 1] []) (.reg (.gpr 8))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.sib 2 (some 1) 0 .none) s ((π.pc code 9) + BitVec.ofNat 64 5)) 1)) (movzxR32M8Effect (π.pc code 9) 5 8 (.sib 2 (some 1) 0 .none)) (Reg.operands [.gpr 2, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 10) (leaR64Effect (π.pc code 10) 9 (.base 1 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 9)) [.gpr 1] []) (.reg (.gpr 9))) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (leaR64Effect (π.pc code 10) 9 (.base 1 (.d8 0x1))) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 61) (.exec (π.pc code 11) (ForAllInputs (DataStorePre (π.pc code 11) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 11) 9 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 9, .gpr 6] [])) #v[59, 6]
    (.letOp (n := 62) (.out (π.pc code 12) (movR32R32Effect (π.pc code 12) 3 3 8) (EffectPart.reads (.reg (.gpr 3)) [.gpr 8] []) (.reg (.gpr 3))) #v[57]
    (.letOp (n := 63) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR32R32Effect (π.pc code 12) 3 3 8) (Reg.operands [.gpr 8] [])) #v[57]
    (.letOp (n := 64) (.out (π.pc code 13) (shrR32Effect (π.pc code 13) 3 3 5) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 3))) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (shrR32Effect (π.pc code 13) 3 3 5) (Reg.operands [.gpr 3, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[62]
    (.letOp (n := 66) (.out (π.pc code 14) (andR32Imm8Effect (π.pc code 14) 4 8 0x1f) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 67) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (andR32Imm8Effect (π.pc code 14) 4 8 0x1f) (Reg.operands [.gpr 8] [])) #v[57]
    (.letOp (n := 68) (.out (π.pc code 15) (cmpR32Imm8Effect (π.pc code 15) 3 3 0x7) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[64]
    (.letOp (n := 69) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (cmpR32Imm8Effect (π.pc code 15) 3 3 0x7) (Reg.operands [.gpr 3] [])) #v[64]
    (.letOp (n := 70) (.pure (condOp 4)) #v[68]
    (.terminate (.condBr (Fin.last 70) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 66), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 64), (4, 4), (5, 5), (6, 6), (7, 7), (8, 66), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (19, 68), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[57, 3]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 61) (.out (π.pc code 3) (subR64Imm8Effect (π.pc code 3) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (subR64Imm8Effect (π.pc code 3) 4 0x10) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64M64Effect (π.pc code 4) 0 (.base 6 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 6 (.d8 0x8)) s ((π.pc code 4) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 4) 0 (.base 6 (.d8 0x8))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64M64Effect (π.pc code 5) 1 (.base 6 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.base 6 (.d8 0x10)) s ((π.pc code 5) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 5) 1 (.base 6 (.d8 0x10))) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 67) (.out (π.pc code 6) (cmpR64R64Effect (π.pc code 6) 1 0) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 0] []) (.flag .CF)) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (cmpR64R64Effect (π.pc code 6) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[65, 63]
    (.letOp (n := 69) (.pure (condOp 3)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 15, RegMap.args [(0, 63), (1, 65), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 1, RegMap.args [(0, 63), (1, 65), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) (.node
    (b35 π) .nil .nil) .nil) (.node (b27 π) .nil .nil))) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) (.node (b33 π) .nil .nil) .nil) (.node (b25 π) .nil .nil)) (.node (b13 π) (.node
    (b21 π) .nil .nil) (.node (b29 π) .nil .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) (.node (b32 π) .nil .nil) .nil) (.node (b24 π) .nil .nil)) (.node (b12 π)
    (.node (b20 π) .nil .nil) (.node (b28 π) .nil .nil))) (.node (b6 π) (.node (b10 π) (.node
    (b18 π) (.node (b34 π) .nil .nil) .nil) (.node (b26 π) .nil .nil)) (.node (b14 π) (.node
    (b22 π) .nil .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_405e70", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x405e70 : Nat := 0
noncomputable abbrev block_0x405e8a : Nat := 1
noncomputable abbrev block_0x405ea9 : Nat := 2
noncomputable abbrev block_0x405eb2 : Nat := 3
noncomputable abbrev block_0x405eb8 : Nat := 4
noncomputable abbrev block_0x405ebc : Nat := 5
noncomputable abbrev block_0x405ec5 : Nat := 6
noncomputable abbrev block_0x405ed1 : Nat := 7
noncomputable abbrev block_0x405ed9 : Nat := 8
noncomputable abbrev block_0x405ee0 : Nat := 9
noncomputable abbrev block_0x405ef2 : Nat := 10
noncomputable abbrev block_0x405efa : Nat := 11
noncomputable abbrev block_0x405eff : Nat := 12
noncomputable abbrev block_0x405f12 : Nat := 13
noncomputable abbrev block_0x405f1c : Nat := 14
noncomputable abbrev block_0x405f1e : Nat := 15
noncomputable abbrev block_0x405f27 : Nat := 16
noncomputable abbrev block_0x405f3a : Nat := 17
noncomputable abbrev block_0x405f47 : Nat := 18
noncomputable abbrev block_0x405f53 : Nat := 19
noncomputable abbrev block_0x405f61 : Nat := 20
noncomputable abbrev block_0x405f74 : Nat := 21
noncomputable abbrev block_0x405f7d : Nat := 22
noncomputable abbrev block_0x405f85 : Nat := 23
noncomputable abbrev block_0x405f9a : Nat := 24
noncomputable abbrev block_0x405fad : Nat := 25
noncomputable abbrev block_0x405fb6 : Nat := 26
noncomputable abbrev block_0x405fbe : Nat := 27
noncomputable abbrev block_0x405fd0 : Nat := 28
noncomputable abbrev block_0x405fd3 : Nat := 29
noncomputable abbrev block_0x405fdd : Nat := 30
noncomputable abbrev block_0x405fe1 : Nat := 31
noncomputable abbrev block_0x405fe3 : Nat := 32
noncomputable abbrev block_0x405fef : Nat := 33
noncomputable abbrev block_0x405ffd : Nat := 34
noncomputable abbrev block_0x406002 : Nat := 35

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 36 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 36 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_405e70
