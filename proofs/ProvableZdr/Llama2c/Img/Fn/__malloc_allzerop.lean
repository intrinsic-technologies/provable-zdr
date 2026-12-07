/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Bt
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cbw
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__malloc_allzerop

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x40, 0xF6, 0xC7, 0x0F, 0x74, 0x01, 0xF4, 0x0F, 0xB6, 0x57, 0xFD, 0x0F, 0xB7, 0x77, 0xFE, 0x41,
    0x89, 0xD0, 0x83, 0xE2, 0x1F, 0x41, 0x83, 0xE0, 0x1F, 0x80, 0x7F, 0xFC, 0x00, 0x74, 0x12, 0x85,
    0xF6, 0x74, 0x01, 0xF4, 0x48, 0x63, 0x77, 0xF8, 0x81, 0xFE, 0xFF, 0xFF, 0x00, 0x00, 0x7F, 0x01,
    0xF4, 0x89, 0xF0, 0xC1, 0xE0, 0x04, 0x48, 0x98, 0x48, 0x29, 0xC7, 0x48, 0x8B, 0x47, 0xF0, 0x48,
    0x8D, 0x4F, 0xF0, 0x48, 0x3B, 0x48, 0x10, 0x74, 0x01, 0xF4, 0x0F, 0xB6, 0x48, 0x20, 0x83, 0xE1,
    0x1F, 0x39, 0xCA, 0x7E, 0x01, 0xF4, 0x8B, 0x48, 0x18, 0x44, 0x0F, 0xA3, 0xC1, 0x73, 0x01, 0xF4,
    0x8B, 0x48, 0x1C, 0x44, 0x0F, 0xA3, 0xC1, 0x73, 0x01, 0xF4, 0x48, 0x89, 0xC1, 0x48, 0x8B, 0x3D,
    0x00, 0x00, 0x00, 0x00, 0x48, 0x81, 0xE1, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0x39, 0x39, 0x74, 0x01,
    0xF4, 0x0F, 0xB7, 0x78, 0x20, 0x89, 0xF9, 0x66, 0xC1, 0xE9, 0x06, 0x83, 0xE1, 0x3F, 0x80, 0xF9,
    0x2F, 0x77, 0x36, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x83, 0xE1, 0x3F, 0x41, 0x89, 0xD0,
    0x0F, 0xB7, 0x0C, 0x4F, 0x44, 0x0F, 0xAF, 0xC1, 0x44, 0x39, 0xC6, 0x7D, 0x10, 0xF4, 0x0F, 0xB7,
    0x48, 0x20, 0x66, 0xC1, 0xE9, 0x06, 0x83, 0xE1, 0x3F, 0x0F, 0xB7, 0x0C, 0x4F, 0x83, 0xC2, 0x01,
    0x0F, 0xAF, 0xD1, 0x39, 0xD6, 0x7C, 0x0C, 0xEB, 0x09, 0xF7, 0xD7, 0x66, 0xF7, 0xC7, 0xC0, 0x0F,
    0x74, 0x73, 0xF4, 0x48, 0x81, 0x78, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x76, 0x19, 0x48, 0x8B, 0x50,
    0x20, 0x48, 0x81, 0xE2, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0xC1, 0xEA, 0x04, 0x48, 0x83, 0xEA, 0x01,
    0x48, 0x39, 0xF2, 0x73, 0x01, 0xF4, 0x0F, 0xB7, 0x50, 0x20, 0x66, 0xC1, 0xEA, 0x06, 0x83, 0xE2,
    0x3F, 0x80, 0xFA, 0x2F, 0x77, 0x49, 0x31, 0xC9, 0xF6, 0x40, 0x20, 0x1F, 0x75, 0x46, 0x48, 0x81,
    0x78, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x76, 0x3C, 0x48, 0x8B, 0x48, 0x20, 0x83, 0xE2, 0x3F, 0x48,
    0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x0F, 0xB7, 0x04, 0x50, 0x48, 0x81, 0xE1, 0x00, 0xF0, 0xFF,
    0xFF, 0xC1, 0xE0, 0x04, 0x48, 0x83, 0xE9, 0x10, 0x48, 0x98, 0x48, 0x39, 0xC1, 0x0F, 0x92, 0xC1,
    0x0F, 0xB6, 0xC9, 0xEB, 0x0F, 0x48, 0x81, 0x78, 0x20, 0xFF, 0x0F, 0x00, 0x00, 0x77, 0x8E, 0xB9,
    0x01, 0x00, 0x00, 0x00, 0x89, 0xC8, 0xC3]
  instrs := [(0x0, 4), (0x4, 2), (0x6, 1), (0x7, 4), (0xb, 4), (0xf, 3), (0x12, 3), (0x15, 4),
    (0x19, 4), (0x1d, 2), (0x1f, 2), (0x21, 2), (0x23, 1), (0x24, 4), (0x28, 6), (0x2e, 2),
    (0x30, 1), (0x31, 2), (0x33, 3), (0x36, 2), (0x38, 3), (0x3b, 4), (0x3f, 4), (0x43, 4),
    (0x47, 2), (0x49, 1), (0x4a, 4), (0x4e, 3), (0x51, 2), (0x53, 2), (0x55, 1), (0x56, 3),
    (0x59, 4), (0x5d, 2), (0x5f, 1), (0x60, 3), (0x63, 4), (0x67, 2), (0x69, 1), (0x6a, 3),
    (0x6d, 7), (0x74, 7), (0x7b, 3), (0x7e, 2), (0x80, 1), (0x81, 4), (0x85, 2), (0x87, 4),
    (0x8b, 3), (0x8e, 3), (0x91, 2), (0x93, 7), (0x9a, 3), (0x9d, 3), (0xa0, 4), (0xa4, 4),
    (0xa8, 3), (0xab, 2), (0xad, 1), (0xbd, 3), (0xc0, 3), (0xc3, 2), (0xc5, 2), (0xc7, 2),
    (0xc9, 2), (0xcb, 5), (0xd0, 2), (0xd2, 1), (0xd3, 8), (0xdb, 2), (0xdd, 4), (0xe1, 7),
    (0xe8, 4), (0xec, 4), (0xf0, 3), (0xf3, 2), (0xf5, 1), (0xf6, 4), (0xfa, 4), (0xfe, 3),
    (0x101, 3), (0x104, 2), (0x106, 2), (0x108, 4), (0x10c, 2), (0x10e, 8), (0x116, 2), (0x118, 4),
    (0x11c, 3), (0x11f, 7), (0x126, 4), (0x12a, 7), (0x131, 3), (0x134, 4), (0x138, 2), (0x13a, 3),
    (0x13d, 3), (0x140, 3), (0x143, 2), (0x145, 8), (0x14d, 2), (0x14f, 5), (0x154, 2), (0x156, 1)]
  relocs := [⟨0x70, .pc32, "__malloc_context", (-4)⟩, ⟨0x96, .pc32, "__malloc_size_classes", (-4)⟩,
    ⟨0x122, .pc32, "__malloc_size_classes", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0x7 (.node 0x15 (.node 0x2e (.node 0x56
    (.node 0xc7 .nil .nil) (.node 0x13a .nil .nil)) (.node 0x87 (.node 0xfe .nil .nil) .nil))
    (.node 0x43 (.node 0x6a (.node 0xe1 .nil .nil) (.node 0x156 .nil .nil)) (.node 0xa4
    (.node 0x118 .nil .nil) .nil))) (.node 0x21 (.node 0x36 (.node 0x60 (.node 0xd2 .nil .nil)
    (.node 0x145 .nil .nil)) (.node 0x93 (.node 0x108 .nil .nil) .nil)) (.node 0x4e (.node 0x7e
    (.node 0xf3 .nil .nil) .nil) (.node 0xbd (.node 0x12a .nil .nil) .nil)))) (.node 0xf
    (.node 0x1d (.node 0x31 (.node 0x5d (.node 0xcb .nil .nil) (.node 0x140 .nil .nil))
    (.node 0x8e (.node 0x104 .nil .nil) .nil)) (.node 0x49 (.node 0x74
    (.node 0xec .nil .nil) .nil) (.node 0xab (.node 0x11f .nil .nil) .nil))) (.node 0x24
    (.node 0x3b (.node 0x67 (.node 0xdb .nil .nil) (.node 0x14f .nil .nil)) (.node 0x9d
    (.node 0x10e .nil .nil) .nil)) (.node 0x53 (.node 0x81 (.node 0xf6 .nil .nil) .nil)
    (.node 0xc3 (.node 0x134 .nil .nil) .nil))))) (.node 0x6 (.node 0xb (.node 0x19 (.node 0x30
    (.node 0x59 (.node 0xc9 .nil .nil) (.node 0x13d .nil .nil)) (.node 0x8b
    (.node 0x101 .nil .nil) .nil)) (.node 0x47 (.node 0x6d (.node 0xe8 .nil .nil) .nil)
    (.node 0xa8 (.node 0x11c .nil .nil) .nil))) (.node 0x23 (.node 0x38 (.node 0x63
    (.node 0xd3 .nil .nil) (.node 0x14d .nil .nil)) (.node 0x9a (.node 0x10c .nil .nil) .nil))
    (.node 0x51 (.node 0x80 (.node 0xf5 .nil .nil) .nil) (.node 0xc0
    (.node 0x131 .nil .nil) .nil)))) (.node 0x12 (.node 0x1f (.node 0x33 (.node 0x5f
    (.node 0xd0 .nil .nil) (.node 0x143 .nil .nil)) (.node 0x91 (.node 0x106 .nil .nil) .nil))
    (.node 0x4a (.node 0x7b (.node 0xf0 .nil .nil) .nil) (.node 0xad
    (.node 0x126 .nil .nil) .nil))) (.node 0x28 (.node 0x3f (.node 0x69 (.node 0xdd .nil .nil)
    (.node 0x154 .nil .nil)) (.node 0xa0 (.node 0x116 .nil .nil) .nil)) (.node 0x55 (.node 0x85
    (.node 0xfa .nil .nil) .nil) (.node 0xc5 (.node 0x138 .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0x2 (.node 0xa (.node 0x11 (.node 0x27 (.node 0x63 .nil .nil) .nil)
    (.node 0x43 .nil .nil)) (.node 0x1f (.node 0x3a .nil .nil) (.node 0x4d .nil .nil))) (.node 0xd
    (.node 0x1a (.node 0x2d (.node 0x66 .nil .nil) .nil) (.node 0x46 .nil .nil)) (.node 0x23
    (.node 0x3f .nil .nil) (.node 0x55 .nil .nil)))) (.node 0x3 (.node 0xc (.node 0x19 (.node 0x2c
    (.node 0x65 .nil .nil) .nil) (.node 0x44 .nil .nil)) (.node 0x22 (.node 0x3b .nil .nil)
    (.node 0x52 .nil .nil))) (.node 0x10 (.node 0x1e (.node 0x33 .nil .nil)
    (.node 0x4c .nil .nil)) (.node 0x26 (.node 0x40 .nil .nil) (.node 0x57 .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 1] (.node [0] (.node [2, 1] (.node [2, 2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 1]
    (.node [3, 1] .nil .nil) .nil) (.node [0] .nil .nil)) (.node [2, 2, 1] (.node [0] .nil .nil)
    (.node [2, 2, 2, 3, 1] .nil .nil))) (.node [2, 4, 1] (.node [2, 2, 4, 1]
    (.node [2, 2, 2, 2, 3, 1] (.node [2, 3] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 1] .nil .nil))
    (.node [2, 2, 1] (.node [0] .nil .nil) (.node [3, 1] .nil .nil))))
    (.node [2, 2, 2, 2, 2, 2, 1] (.node [0] (.node [0] (.node [0] (.node [2] .nil .nil) .nil)
    (.node [3, 1] .nil .nil)) (.node [0] (.node [2, 2, 3, 1] .nil .nil)
    (.node [2, 2, 1] .nil .nil))) (.node [0] (.node [0] (.node [2, 2, 2, 2, 2, 3, 1] .nil .nil)
    (.node [0] .nil .nil)) (.node [0] (.node [2, 2, 1] .nil .nil)
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0feb8 (.node 0x0 (.node 0x6dff81ffc0fffc (.node 0x6dff81ffc0fffc
    (.node 0x6dff81ffc0ff7d (.node 0x6dff81ffc0fffd .nil .nil) .nil) (.node 0x0 .nil .nil))
    (.node 0x6dff81ffc0ff7d (.node 0x0 .nil .nil) (.node 0x6dff81ffc0fff9 .nil .nil)))
    (.node 0x6dff81ffc0ffbc (.node 0x6dff81ffc0ff7d (.node 0x6dff81ffc0ff7d
    (.node 0x6dff81ffc0fffe .nil .nil) .nil) (.node 0x6dff81ffc0fff9 .nil .nil))
    (.node 0x6dff81ffc0ff7d (.node 0x0 .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))))
    (.node 0x6dff81ffc0feb8 (.node 0x0 (.node 0x0 (.node 0x0
    (.node 0x6dff81ffc0fffc .nil .nil) .nil) (.node 0x6dff81ffc0fff9 .nil .nil)) (.node 0x0
    (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0fffd .nil .nil))) (.node 0x0 (.node 0x0
    (.node 0x6dff81ffc0fe7f .nil .nil) (.node 0x0 .nil .nil)) (.node 0x0
    (.node 0x6dff81ffc0fffd .nil .nil) (.node 0x6dff81ffc0fffd .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b33 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 102) (movR32R32Effect (π.pc code 102) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 102) (fun s => s.RIP = (π.pc code 102)) (movR32R32Effect (π.pc code 102) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 103) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 103) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 103) (ForAllInputs (DataRetPre (π.pc code 103))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b32 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 101) (movR32Imm32Effect (π.pc code 101) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 101) (fun s => s.RIP = (π.pc code 101)) (movR32Imm32Effect (π.pc code 101) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 33, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 99) (cmpMImm32Effect (π.pc code 99) 8 64 (.base 0 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 99) (cmpMImm32Effect (π.pc code 99) 8 64 (.base 0 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 99) (ForAllInputs (DataLoadPre (π.pc code 99) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 99) + BitVec.ofNat 64 8)) 8)) (cmpMImm32Effect (π.pc code 99) 8 64 (.base 0 (.d8 0x20)) 0xfff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 25, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 32, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b30 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 87) (movR64M64Effect (π.pc code 87) 1 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 87) (ForAllInputs (DataLoadPre (π.pc code 87) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 87) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 87) 1 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 88) (andR32Imm8Effect (π.pc code 88) 3 2 0x3f) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 88) (fun s => s.RIP = (π.pc code 88)) (andR32Imm8Effect (π.pc code 88) 3 2 0x3f) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 89) (leaR64Effect (π.pc code 89) 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (leaR64Effect (π.pc code 89) 0 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 90) (movzxR32M16Effect (π.pc code 90) 4 0 (.sib 0 (some 2) 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 90) (ForAllInputs (DataLoadPre (π.pc code 90) (fun s => AddrMode.addr (.sib 0 (some 2) 1 .none) s ((π.pc code 90) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 90) 4 0 (.sib 0 (some 2) 1 .none)) (Reg.operands [.gpr 0, .gpr 2] [])) #v[59, 57]
    (.letOp (n := 63) (.out (π.pc code 91) (andR64Imm32Effect (π.pc code 91) 1 0xfffff000) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (andR64Imm32Effect (π.pc code 91) 1 0xfffff000) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 92) (shlR32Effect (π.pc code 92) 3 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (shlR32Effect (π.pc code 92) 3 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 93) (subR64Imm8Effect (π.pc code 93) 1 0x10) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 93) (fun s => s.RIP = (π.pc code 93)) (subR64Imm8Effect (π.pc code 93) 1 0x10) (Reg.operands [.gpr 1] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 94) (cdqeEffect (π.pc code 94) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 70) (.exec (π.pc code 94) (fun s => s.RIP = (π.pc code 94)) (cdqeEffect (π.pc code 94) 2) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 71) (.out (π.pc code 95) (cmpR64R64Effect (π.pc code 95) 1 0) (EffectPart.reads (.flag .CF) [.gpr 1, .gpr 0] []) (.flag .CF)) #v[67, 69]
    (.letOp (n := 72) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (cmpR64R64Effect (π.pc code 95) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[67, 69]
    (.letOp (n := 73) (.out (π.pc code 96) (atFlags (condHolds 2) (setccR8Effect (π.pc code 96) 3 1)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF]) (.reg (.gpr 1))) #v[67, 71]
    (.letOp (n := 74) (.exec (π.pc code 96) (fun s => s.RIP = (π.pc code 96)) (atFlags (condHolds 2) (setccR8Effect (π.pc code 96) 3 1)) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF])) #v[67, 71]
    (.letOp (n := 75) (.out (π.pc code 97) (movzxR32R8Effect (π.pc code 97) 3 1 1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[73]
    (.letOp (n := 76) (.exec (π.pc code 97) (fun s => s.RIP = (π.pc code 97)) (movzxR32R8Effect (π.pc code 97) 3 1 1) (Reg.operands [.gpr 1] [])) #v[73]
    (.terminate (.br ⟨.local 33, RegMap.args [(0, 69), (1, 75), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 71), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77⟩)))))))))))))))))))))))

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 85) (cmpMImm32Effect (π.pc code 85) 8 64 (.base 0 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 85) (cmpMImm32Effect (π.pc code 85) 8 64 (.base 0 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 85) (ForAllInputs (DataLoadPre (π.pc code 85) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 85) + BitVec.ofNat 64 8)) 8)) (cmpMImm32Effect (π.pc code 85) 8 64 (.base 0 (.d8 0x20)) 0xfff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 33, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 30, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (xorR32R32Effect (π.pc code 82) 2 1 1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (xorR32R32Effect (π.pc code 82) 2 1 1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 83) (testM8Imm8Effect (π.pc code 83) 4 (.base 0 (.d8 0x20)) 0x1f) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 83) (ForAllInputs (DataLoadPre (π.pc code 83) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 83) + BitVec.ofNat 64 4)) 1)) (testM8Imm8Effect (π.pc code 83) 4 (.base 0 (.d8 0x20)) 0x1f) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 33, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 29, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b27 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 77) (movzxR32M16Effect (π.pc code 77) 4 2 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 77) (ForAllInputs (DataLoadPre (π.pc code 77) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 77) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 77) 4 2 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 78) (shrR16Effect (π.pc code 78) 4 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (shrR16Effect (π.pc code 78) 4 2 6) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 79) (andR32Imm8Effect (π.pc code 79) 3 2 0x3f) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (andR32Imm8Effect (π.pc code 79) 3 2 0x3f) (Reg.operands [.gpr 2] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 80) (cmpR8Imm8Effect (π.pc code 80) 3 2 0x2f) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[59]
    (.letOp (n := 62) (.out (π.pc code 80) (cmpR8Imm8Effect (π.pc code 80) 3 2 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 80) (fun s => s.RIP = (π.pc code 80)) (cmpR8Imm8Effect (π.pc code 80) 3 2 0x2f) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 64) (.pure (condOp 7)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 32, RegMap.args [(0, 0), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 28, RegMap.args [(0, 0), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b26 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 26)) 55⟩ { target := .local 26, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 70) (movR64M64Effect (π.pc code 70) 2 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 70) (ForAllInputs (DataLoadPre (π.pc code 70) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 70) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 70) 2 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 71) (andR64Imm32Effect (π.pc code 71) 2 0xfffff000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 71) (fun s => s.RIP = (π.pc code 71)) (andR64Imm32Effect (π.pc code 71) 2 0xfffff000) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 72) (shrR64Effect (π.pc code 72) 4 2 4) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (shrR64Effect (π.pc code 72) 4 2 4) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 73) (subR64Imm8Effect (π.pc code 73) 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (subR64Imm8Effect (π.pc code 73) 2 0x1) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 74) (cmpR64R64Effect (π.pc code 74) 2 6) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 6] []) (.flag .CF)) #v[61, 6]
    (.letOp (n := 64) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (cmpR64R64Effect (π.pc code 74) 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[61, 6]
    (.letOp (n := 65) (.pure (condOp 3)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 27, RegMap.args [(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 26, RegMap.args [(0, 0), (2, 61), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (cmpMImm32Effect (π.pc code 68) 8 64 (.base 0 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 68) (cmpMImm32Effect (π.pc code 68) 8 64 (.base 0 (.d8 0x20)) 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 68) + BitVec.ofNat 64 8)) 8)) (cmpMImm32Effect (π.pc code 68) 8 64 (.base 0 (.d8 0x20)) 0xfff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 27, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 25, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b23 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 23)) 55⟩ { target := .local 23, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (notR32Effect (π.pc code 64) 2 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (notR32Effect (π.pc code 64) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 65) (testR16Imm16Effect (π.pc code 65) 5 7 0xfc0) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (testR16Imm16Effect (π.pc code 65) 5 7 0xfc0) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 31, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 23, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b21 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 23, RegMap.args (entryMap (live 21)) 55⟩)

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (addR32Imm8Effect (π.pc code 59) 3 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (addR32Imm8Effect (π.pc code 59) 3 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 60) (imulR32R32Effect (π.pc code 60) 3 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (imulR32R32Effect (π.pc code 60) 3 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 61) (cmpR32R32Effect (π.pc code 61) 2 6 2) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 2] []) (.flag .SF)) #v[6, 57]
    (.letOp (n := 60) (.out (π.pc code 61) (cmpR32R32Effect (π.pc code 61) 2 6 2) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 2] []) (.flag .OF)) #v[6, 57]
    (.letOp (n := 61) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (cmpR32R32Effect (π.pc code 61) 2 6 2) (Reg.operands [.gpr 6, .gpr 2] [])) #v[6, 57]
    (.letOp (n := 62) (.pure (condOp 12)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (21, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b19 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 19)) 55⟩ { target := .local 19, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (leaR64Effect (π.pc code 51) 7 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (leaR64Effect (π.pc code 51) 7 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 52) (andR32Imm8Effect (π.pc code 52) 3 1 0x3f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (andR32Imm8Effect (π.pc code 52) 3 1 0x3f) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 53) (movR32R32Effect (π.pc code 53) 3 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2] []) (.reg (.gpr 8))) #v[2]
    (.letOp (n := 60) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (movR32R32Effect (π.pc code 53) 3 8 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 61) (.out (π.pc code 54) (movzxR32M16Effect (π.pc code 54) 4 1 (.sib 7 (some 1) 1 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7, .gpr 1] []) (.reg (.gpr 1))) #v[55, 57]
    (.letOp (n := 62) (.exec (π.pc code 54) (ForAllInputs (DataLoadPre (π.pc code 54) (fun s => AddrMode.addr (.sib 7 (some 1) 1 .none) s ((π.pc code 54) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 54) 4 1 (.sib 7 (some 1) 1 .none)) (Reg.operands [.gpr 7, .gpr 1] [])) #v[55, 57]
    (.letOp (n := 63) (.out (π.pc code 55) (imulR32R32Effect (π.pc code 55) 4 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 1] []) (.reg (.gpr 8))) #v[59, 61]
    (.letOp (n := 64) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (imulR32R32Effect (π.pc code 55) 4 8 1) (Reg.operands [.gpr 8, .gpr 1] [])) #v[59, 61]
    (.letOp (n := 65) (.out (π.pc code 56) (cmpR32R32Effect (π.pc code 56) 3 6 8) (EffectPart.reads (.flag .SF) [.gpr 6, .gpr 8] []) (.flag .SF)) #v[6, 63]
    (.letOp (n := 66) (.out (π.pc code 56) (cmpR32R32Effect (π.pc code 56) 3 6 8) (EffectPart.reads (.flag .OF) [.gpr 6, .gpr 8] []) (.flag .OF)) #v[6, 63]
    (.letOp (n := 67) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (cmpR32R32Effect (π.pc code 56) 3 6 8) (Reg.operands [.gpr 6, .gpr 8] [])) #v[6, 63]
    (.letOp (n := 68) (.pure (condOp 13)) #v[65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 20, RegMap.args [(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 19, RegMap.args [(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 65), (21, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movzxR32M16Effect (π.pc code 45) 4 7 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 45) (ForAllInputs (DataLoadPre (π.pc code 45) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 45) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 45) 4 7 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 46) (movR32R32Effect (π.pc code 46) 2 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (movR32R32Effect (π.pc code 46) 2 1 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 47) (shrR16Effect (π.pc code 47) 4 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (shrR16Effect (π.pc code 47) 4 1 6) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 48) (andR32Imm8Effect (π.pc code 48) 3 1 0x3f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (andR32Imm8Effect (π.pc code 48) 3 1 0x3f) (Reg.operands [.gpr 1] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 49) (cmpR8Imm8Effect (π.pc code 49) 3 1 0x2f) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 49) (cmpR8Imm8Effect (π.pc code 49) 3 1 0x2f) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (cmpR8Imm8Effect (π.pc code 49) 3 1 0x2f) (Reg.operands [.gpr 1] [])) #v[61]
    (.letOp (n := 66) (.pure (condOp 7)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 22, RegMap.args [(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 18, RegMap.args [(0, 0), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b16 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 16)) 55⟩ { target := .local 16, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movR64R64Effect (π.pc code 39) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (movR64R64Effect (π.pc code 39) 1 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 40) (movR64M64Effect (π.pc code 40) 7 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 40) (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 40) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 40) 7 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 41) (andR64Imm32Effect (π.pc code 41) 1 0xfffff000) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (andR64Imm32Effect (π.pc code 41) 1 0xfffff000) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 42) (cmpMREffect (π.pc code 42) 3 64 7 (.base 1 .none)) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 1] []) (.flag .ZF)) #v[57, 59]
    (.letOp (n := 62) (.exec (π.pc code 42) (ForAllInputs (DataLoadPre (π.pc code 42) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 42) + BitVec.ofNat 64 3)) 8)) (cmpMREffect (π.pc code 42) 3 64 7 (.base 1 .none)) (Reg.operands [.gpr 7, .gpr 1] [])) #v[57, 59]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 17, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b14 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 14)) 55⟩ { target := .local 14, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (movR32M32LowEffect (π.pc code 35) 1 (.base 0 (.d8 0x1c))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.base 0 (.d8 0x1c)) s ((π.pc code 35) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 35) 1 (.base 0 (.d8 0x1c))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 36) (btR32R32Effect (π.pc code 36) 4 1 8) (Reg.operands [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .CF)) #v[55, 8]
    (.letOp (n := 58) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (btR32R32Effect (π.pc code 36) 4 1 8) (Reg.operands [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 8]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 15, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 12)) 55⟩ { target := .local 12, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 31) (movR32M32LowEffect (π.pc code 31) 1 (.base 0 (.d8 0x18))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 31) (ForAllInputs (DataLoadPre (π.pc code 31) (fun s => AddrMode.addr (.base 0 (.d8 0x18)) s ((π.pc code 31) + BitVec.ofNat 64 3)) 4)) (movR32M32LowEffect (π.pc code 31) 1 (.base 0 (.d8 0x18))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 32) (btR32R32Effect (π.pc code 32) 4 1 8) (Reg.operands [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.flag .CF)) #v[55, 8]
    (.letOp (n := 58) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (btR32R32Effect (π.pc code 32) 4 1 8) (Reg.operands [.gpr 1, .gpr 8, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55, 8]
    (.letOp (n := 59) (.pure (condOp 3)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 13, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b10 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 10)) 55⟩ { target := .local 10, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (movzxR32M8Effect (π.pc code 26) 4 1 (.base 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 26) (ForAllInputs (DataLoadPre (π.pc code 26) (fun s => AddrMode.addr (.base 0 (.d8 0x20)) s ((π.pc code 26) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 26) 4 1 (.base 0 (.d8 0x20))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 27) (andR32Imm8Effect (π.pc code 27) 3 1 0x1f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (andR32Imm8Effect (π.pc code 27) 3 1 0x1f) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 28) (cmpR32R32Effect (π.pc code 28) 2 2 1) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 1] []) (.flag .ZF)) #v[2, 57]
    (.letOp (n := 60) (.out (π.pc code 28) (cmpR32R32Effect (π.pc code 28) 2 2 1) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 1] []) (.flag .SF)) #v[2, 57]
    (.letOp (n := 61) (.out (π.pc code 28) (cmpR32R32Effect (π.pc code 28) 2 2 1) (EffectPart.reads (.flag .OF) [.gpr 2, .gpr 1] []) (.flag .OF)) #v[2, 57]
    (.letOp (n := 62) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (cmpR32R32Effect (π.pc code 28) 2 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[2, 57]
    (.letOp (n := 63) (.pure (condOp 14)) #v[59, 60, 61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 11, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (20, 60), (21, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b8 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 8)) 55⟩ { target := .local 8, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR32R32Effect (π.pc code 17) 2 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR32R32Effect (π.pc code 17) 2 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 18) (shlR32Effect (π.pc code 18) 3 0 4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (shlR32Effect (π.pc code 18) 3 0 4) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 19) (cdqeEffect (π.pc code 19) 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (cdqeEffect (π.pc code 19) 2) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 20) (subR64R64Effect (π.pc code 20) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0] []) (.reg (.gpr 7))) #v[7, 59]
    (.letOp (n := 62) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (subR64R64Effect (π.pc code 20) 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 59]
    (.letOp (n := 63) (.out (π.pc code 21) (movR64M64Effect (π.pc code 21) 0 (.base 7 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.base 7 (.d8 0xf0)) s ((π.pc code 21) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 21) 0 (.base 7 (.d8 0xf0))) (Reg.operands [.gpr 7] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 22) (leaR64Effect (π.pc code 22) 1 (.base 7 (.d8 0xf0))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (leaR64Effect (π.pc code 22) 1 (.base 7 (.d8 0xf0))) (Reg.operands [.gpr 7] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 23) (cmpR64M64Effect (π.pc code 23) 1 (.base 0 (.d8 0x10))) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 0] []) (.flag .ZF)) #v[65, 63]
    (.letOp (n := 68) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.base 0 (.d8 0x10)) s ((π.pc code 23) + BitVec.ofNat 64 4)) 8)) (cmpR64M64Effect (π.pc code 23) 1 (.base 0 (.d8 0x10))) (Reg.operands [.gpr 1, .gpr 0] [])) #v[65, 63]
    (.letOp (n := 69) (.pure (condOp 4)) #v[67]
    (.terminate (.condBr (Fin.last 69) ⟨.local 9, RegMap.args [(0, 63), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 8, RegMap.args [(0, 63), (1, 65), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 67), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b6 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 6)) 55⟩ { target := .local 6, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movsxdR64M32Effect (π.pc code 13) 4 6 (.base 7 (.d8 0xf8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.base 7 (.d8 0xf8)) s ((π.pc code 13) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 13) 4 6 (.base 7 (.d8 0xf8))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 14) (cmpR32Imm32Effect (π.pc code 14) 6 6 0xffff) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 14) (cmpR32Imm32Effect (π.pc code 14) 6 6 0xffff) (EffectPart.reads (.flag .SF) [.gpr 6] []) (.flag .SF)) #v[55]
    (.letOp (n := 59) (.out (π.pc code 14) (cmpR32Imm32Effect (π.pc code 14) 6 6 0xffff) (EffectPart.reads (.flag .OF) [.gpr 6] []) (.flag .OF)) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (cmpR32Imm32Effect (π.pc code 14) 6 6 0xffff) (Reg.operands [.gpr 6] [])) #v[55]
    (.letOp (n := 61) (.pure (condOp 15)) #v[57, 58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 7, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 6, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b4 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 4)) 55⟩ { target := .local 4, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (testR32R32Effect (π.pc code 10) 2 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR32R32Effect (π.pc code 10) 2 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (movzxR32M8Effect (π.pc code 3) 4 2 (.base 7 (.d8 0xfd))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 3) (ForAllInputs (DataLoadPre (π.pc code 3) (fun s => AddrMode.addr (.base 7 (.d8 0xfd)) s ((π.pc code 3) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 3) 4 2 (.base 7 (.d8 0xfd))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 4) (movzxR32M16Effect (π.pc code 4) 4 6 (.base 7 (.d8 0xfe))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 7 (.d8 0xfe)) s ((π.pc code 4) + BitVec.ofNat 64 4)) 2)) (movzxR32M16Effect (π.pc code 4) 4 6 (.base 7 (.d8 0xfe))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 5) (movR32R32Effect (π.pc code 5) 3 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2] []) (.reg (.gpr 8))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32R32Effect (π.pc code 5) 3 8 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 6) (andR32Imm8Effect (π.pc code 6) 3 2 0x1f) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (andR32Imm8Effect (π.pc code 6) 3 2 0x1f) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 7) (andR32Imm8Effect (π.pc code 7) 4 8 0x1f) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 64) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (andR32Imm8Effect (π.pc code 7) 4 8 0x1f) (Reg.operands [.gpr 8] [])) #v[59]
    (.letOp (n := 65) (.out (π.pc code 8) (cmpM8Imm8Effect (π.pc code 8) 4 (.base 7 (.d8 0xfc)) 0x0) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 66) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 7 (.d8 0xfc)) s ((π.pc code 8) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 8) 4 (.base 7 (.d8 0xfc)) 0x0) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 7, RegMap.args [(2, 61), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 3, RegMap.args [(2, 61), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 63), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b1 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.trap, RegMap.args (entryMap (live 1)) 55⟩ { target := .local 1, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (testR8Imm8Effect (π.pc code 0) 7 0xf) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (testR8Imm8Effect (π.pc code 0) 7 0xf) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 2, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 1, RegMap.args [(3, 3), (4, 4), (5, 5), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil)
    (.node (b27 π) .nil .nil))) (.node (b5 π) (.node (b9 π) (.node (b17 π) (.node
    (b33 π) .nil .nil) .nil) (.node (b25 π) .nil .nil)) (.node (b13 π) (.node (b21 π) .nil .nil)
    (.node (b29 π) .nil .nil)))) (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) (.node
    (b32 π) .nil .nil) .nil) (.node (b24 π) .nil .nil)) (.node (b12 π) (.node (b20 π) .nil .nil)
    (.node (b28 π) .nil .nil))) (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) (.node
    (b26 π) .nil .nil)) (.node (b14 π) (.node (b22 π) .nil .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__malloc_allzerop", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x407ab4 : Nat := 0
noncomputable abbrev block_0x407aba : Nat := 1
noncomputable abbrev block_0x407abb : Nat := 2
noncomputable abbrev block_0x407ad3 : Nat := 3
noncomputable abbrev block_0x407ad7 : Nat := 4
noncomputable abbrev block_0x407ad8 : Nat := 5
noncomputable abbrev block_0x407ae4 : Nat := 6
noncomputable abbrev block_0x407ae5 : Nat := 7
noncomputable abbrev block_0x407afd : Nat := 8
noncomputable abbrev block_0x407afe : Nat := 9
noncomputable abbrev block_0x407b09 : Nat := 10
noncomputable abbrev block_0x407b0a : Nat := 11
noncomputable abbrev block_0x407b13 : Nat := 12
noncomputable abbrev block_0x407b14 : Nat := 13
noncomputable abbrev block_0x407b1d : Nat := 14
noncomputable abbrev block_0x407b1e : Nat := 15
noncomputable abbrev block_0x407b34 : Nat := 16
noncomputable abbrev block_0x407b35 : Nat := 17
noncomputable abbrev block_0x407b47 : Nat := 18
noncomputable abbrev block_0x407b61 : Nat := 19
noncomputable abbrev block_0x407b71 : Nat := 20
noncomputable abbrev block_0x407b7b : Nat := 21
noncomputable abbrev block_0x407b7d : Nat := 22
noncomputable abbrev block_0x407b86 : Nat := 23
noncomputable abbrev block_0x407b87 : Nat := 24
noncomputable abbrev block_0x407b91 : Nat := 25
noncomputable abbrev block_0x407ba9 : Nat := 26
noncomputable abbrev block_0x407baa : Nat := 27
noncomputable abbrev block_0x407bba : Nat := 28
noncomputable abbrev block_0x407bc2 : Nat := 29
noncomputable abbrev block_0x407bcc : Nat := 30
noncomputable abbrev block_0x407bf9 : Nat := 31
noncomputable abbrev block_0x407c03 : Nat := 32
noncomputable abbrev block_0x407c08 : Nat := 33

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 34 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 34 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__malloc_allzerop
