/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__fdopen

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x41, 0x89, 0xFC, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x55, 0x48, 0x89, 0xF5,
    0x53, 0x48, 0x83, 0xEC, 0x10, 0x0F, 0xBE, 0x36, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0,
    0x0F, 0x84, 0x0B, 0x01, 0x00, 0x00, 0xBF, 0xF0, 0x04, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x89, 0xC3, 0x48, 0x85, 0xC0, 0x0F, 0x84, 0x00, 0x01, 0x00, 0x00, 0x31, 0xF6, 0x48, 0x89,
    0xC7, 0xBA, 0xE8, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xBE, 0x2B, 0x00, 0x00, 0x00,
    0x48, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85, 0xC0, 0x0F, 0x84, 0xDF, 0x00, 0x00,
    0x00, 0xBE, 0x65, 0x00, 0x00, 0x00, 0x48, 0x89, 0xEF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x85,
    0xC0, 0x74, 0x14, 0x49, 0x63, 0xFC, 0xB8, 0x48, 0x00, 0x00, 0x00, 0xBE, 0x02, 0x00, 0x00, 0x00,
    0xBA, 0x01, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x80, 0x7D, 0x00, 0x61, 0x0F, 0x84, 0xC6, 0x00, 0x00,
    0x00, 0x8B, 0x03, 0x48, 0x8D, 0x93, 0xF0, 0x00, 0x00, 0x00, 0x44, 0x89, 0x63, 0x78, 0x48, 0x89,
    0x53, 0x58, 0x48, 0xC7, 0x43, 0x60, 0x00, 0x04, 0x00, 0x00, 0xC7, 0x83, 0x90, 0x00, 0x00, 0x00,
    0xFF, 0xFF, 0xFF, 0xFF, 0xA8, 0x08, 0x75, 0x23, 0x49, 0x63, 0xFC, 0x48, 0x8D, 0x54, 0x24, 0x08,
    0xB8, 0x10, 0x00, 0x00, 0x00, 0xBE, 0x13, 0x54, 0x00, 0x00, 0x0F, 0x05, 0x48, 0x85, 0xC0, 0x75,
    0x0A, 0xC7, 0x83, 0x90, 0x00, 0x00, 0x00, 0x0A, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x05, 0x00, 0x00,
    0x00, 0x00, 0x80, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x7E, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x66, 0x48, 0x0F, 0x6E, 0xC8, 0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43,
    0x50, 0x66, 0x0F, 0x6C, 0xC1, 0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x43, 0x18,
    0x0F, 0x11, 0x43, 0x40, 0x75, 0x0A, 0xC7, 0x83, 0x8C, 0x00, 0x00, 0x00, 0xFF, 0xFF, 0xFF, 0xFF,
    0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC4, 0x10, 0x5B, 0x5D, 0x41, 0x5C,
    0xC3, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x00, 0x16, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xEB, 0xE8,
    0x31, 0xC0, 0x80, 0x7D, 0x00, 0x72, 0x0F, 0x94, 0xC0, 0x8D, 0x04, 0x85, 0x04, 0x00, 0x00, 0x00,
    0x89, 0x03, 0xE9, 0x0A, 0xFF, 0xFF, 0xFF, 0x41, 0xB8, 0x48, 0x00, 0x00, 0x00, 0x49, 0x63, 0xFC,
    0xBE, 0x03, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xC0, 0x0F, 0x05, 0xF6, 0xC4, 0x04, 0x75, 0x10, 0x80,
    0xCC, 0x04, 0xBE, 0x04, 0x00, 0x00, 0x00, 0x48, 0x63, 0xD0, 0x4C, 0x89, 0xC0, 0x0F, 0x05, 0x8B,
    0x03, 0x0C, 0x80, 0x89, 0x03, 0xE9, 0x09, 0xFF, 0xFF, 0xFF]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 7), (0xc, 1), (0xd, 3), (0x10, 1), (0x11, 4), (0x15, 3),
    (0x18, 5), (0x1d, 3), (0x20, 6), (0x26, 5), (0x2b, 5), (0x30, 3), (0x33, 3), (0x36, 6),
    (0x3c, 2), (0x3e, 3), (0x41, 5), (0x46, 5), (0x4b, 5), (0x50, 3), (0x53, 5), (0x58, 3),
    (0x5b, 6), (0x61, 5), (0x66, 3), (0x69, 5), (0x6e, 3), (0x71, 2), (0x73, 3), (0x76, 5),
    (0x7b, 5), (0x80, 5), (0x85, 2), (0x87, 4), (0x8b, 6), (0x91, 2), (0x93, 7), (0x9a, 4),
    (0x9e, 4), (0xa2, 8), (0xaa, 10), (0xb4, 2), (0xb6, 2), (0xb8, 3), (0xbb, 5), (0xc0, 5),
    (0xc5, 5), (0xca, 2), (0xcc, 3), (0xcf, 2), (0xd1, 10), (0xdb, 7), (0xe2, 7), (0xe9, 8),
    (0xf1, 5), (0xf6, 7), (0xfd, 4), (0x101, 4), (0x105, 7), (0x10c, 4), (0x110, 4), (0x114, 2),
    (0x116, 10), (0x120, 3), (0x123, 5), (0x128, 4), (0x12c, 1), (0x12d, 1), (0x12e, 2), (0x130, 1),
    (0x131, 5), (0x136, 6), (0x13c, 2), (0x13e, 2), (0x140, 2), (0x142, 4), (0x146, 3), (0x149, 7),
    (0x150, 2), (0x152, 5), (0x157, 6), (0x15d, 3), (0x160, 5), (0x165, 3), (0x168, 2), (0x16a, 3),
    (0x16d, 2), (0x16f, 3), (0x172, 5), (0x177, 3), (0x17a, 3), (0x17d, 2), (0x17f, 2), (0x181, 2),
    (0x183, 2), (0x185, 5)]
  relocs := [⟨0x8, .pc32, ".rodata", 289⟩, ⟨0x19, .plt32, "strchr", (-4)⟩,
    ⟨0x2c, .plt32, "malloc", (-4)⟩, ⟨0x47, .plt32, "memset", (-4)⟩, ⟨0x54, .plt32, "strchr", (-4)⟩,
    ⟨0x6a, .plt32, "strchr", (-4)⟩, ⟨0xde, .pc32, "__stdio_write", (-4)⟩,
    ⟨0xe4, .pc32, "__libc", (-4)⟩, ⟨0xed, .pc32, ".data.rel.ro", 36⟩,
    ⟨0xf9, .pc32, "__stdio_seek", (-4)⟩, ⟨0x108, .pc32, "__stdio_close", (-4)⟩,
    ⟨0x124, .plt32, "__ofl_add", (-4)⟩, ⟨0x132, .plt32, "__errno_location", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0xc (.node 0x15 (.node 0x36 (.node 0x76
    (.node 0x114 .nil .nil) (.node 0x181 .nil .nil)) (.node 0xc0 (.node 0x149 .nil .nil) .nil))
    (.node 0x58 (.node 0x9a (.node 0x130 .nil .nil) .nil) (.node 0xe9
    (.node 0x16a .nil .nil) .nil))) (.node 0x26 (.node 0x46 (.node 0x87
    (.node 0x128 .nil .nil) .nil) (.node 0xcf (.node 0x15d .nil .nil) .nil)) (.node 0x69
    (.node 0xb4 (.node 0x13e .nil .nil) .nil) (.node 0x101 (.node 0x177 .nil .nil) .nil))))
    (.node 0x10 (.node 0x1d (.node 0x3e (.node 0x80 (.node 0x120 .nil .nil)
    (.node 0x185 .nil .nil)) (.node 0xca (.node 0x152 .nil .nil) .nil)) (.node 0x61 (.node 0xa2
    (.node 0x136 .nil .nil) .nil) (.node 0xf6 (.node 0x16f .nil .nil) .nil))) (.node 0x30
    (.node 0x50 (.node 0x91 (.node 0x12d .nil .nil) .nil) (.node 0xdb
    (.node 0x165 .nil .nil) .nil)) (.node 0x71 (.node 0xb8 (.node 0x142 .nil .nil) .nil)
    (.node 0x10c (.node 0x17d .nil .nil) .nil))))) (.node 0x5 (.node 0xd (.node 0x18 (.node 0x3c
    (.node 0x7b (.node 0x116 .nil .nil) (.node 0x183 .nil .nil)) (.node 0xc5
    (.node 0x150 .nil .nil) .nil)) (.node 0x5b (.node 0x9e (.node 0x131 .nil .nil) .nil)
    (.node 0xf1 (.node 0x16d .nil .nil) .nil))) (.node 0x2b (.node 0x4b (.node 0x8b
    (.node 0x12c .nil .nil) .nil) (.node 0xd1 (.node 0x160 .nil .nil) .nil)) (.node 0x6e
    (.node 0xb6 (.node 0x140 .nil .nil) .nil) (.node 0x105 (.node 0x17a .nil .nil) .nil))))
    (.node 0x11 (.node 0x20 (.node 0x41 (.node 0x85 (.node 0x123 .nil .nil) .nil) (.node 0xcc
    (.node 0x157 .nil .nil) .nil)) (.node 0x66 (.node 0xaa (.node 0x13c .nil .nil) .nil)
    (.node 0xfd (.node 0x172 .nil .nil) .nil))) (.node 0x33 (.node 0x53 (.node 0x93
    (.node 0x12e .nil .nil) .nil) (.node 0xe2 (.node 0x168 .nil .nil) .nil)) (.node 0x73
    (.node 0xbb (.node 0x146 .nil .nil) .nil) (.node 0x110 (.node 0x17f .nil .nil) .nil))))))
  firsts := (.node 0x0 (.node 0x9 (.node 0xd (.node 0x19 (.node 0x31 (.node 0x5e .nil .nil) .nil)
    (.node 0x49 .nil .nil)) (.node 0x23 (.node 0x40 .nil .nil) (.node 0x56 .nil .nil)))
    (.node 0x14 (.node 0x1e (.node 0x34 .nil .nil) (.node 0x4c .nil .nil)) (.node 0x26
    (.node 0x43 .nil .nil) (.node 0x59 .nil .nil)))) (.node 0xb (.node 0x10 (.node 0x1c
    (.node 0x32 .nil .nil) (.node 0x4a .nil .nil)) (.node 0x25 (.node 0x41 .nil .nil)
    (.node 0x57 .nil .nil))) (.node 0x17 (.node 0x22 (.node 0x35 .nil .nil)
    (.node 0x52 .nil .nil)) (.node 0x2d (.node 0x48 .nil .nil) (.node 0x5d .nil .nil)))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 3] (.node [2, 1] (.node [2, 2, 1] (.node [2, 2, 3] (.node [0]
    (.node [2, 2, 1, 0] .nil .nil) .nil) (.node [1] .nil .nil)) (.node [2, 1]
    (.node [1] .nil .nil) (.node [0] .nil .nil))) (.node [2, 2, 3] (.node [2, 2, 2, 2]
    (.node [1] .nil .nil) (.node [2, 2, 2, 2, 1, 0] .nil .nil)) (.node [2, 1, 1, 1, 1, 2, 1]
    (.node [2, 3, 3, 3, 3] .nil .nil) (.node [2, 2, 2, 2] .nil .nil)))) (.node [2, 3]
    (.node [2, 2, 2, 3] (.node [2, 1] (.node [2, 1] .nil .nil) (.node [2, 0] .nil .nil))
    (.node [2] (.node [2, 3] .nil .nil) (.node [2, 1] .nil .nil))) (.node [2, 1] (.node [0]
    (.node [2, 2, 2, 2, 2, 1, 2, 2, 1, 1, 1] .nil .nil) (.node [2, 2, 2, 2] .nil .nil))
    (.node [2, 2, 2, 2] (.node [3] .nil .nil) (.node [0] .nil .nil)))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fff7 (.node 0x6dff81ffc0ff3f
    (.node 0x6dff81fe40f7fd (.node 0x6dff81fe40ff7a .nil .nil) .nil)
    (.node 0x6dff81ffc0efd7 .nil .nil)) (.node 0x6dff81fe40ff7e (.node 0x6dff81ffc0ff7f .nil .nil)
    (.node 0x6dff81fe40f7fd .nil .nil))) (.node 0x6dff81ffc0ff3f (.node 0x6dff81fe40f738
    (.node 0x6dff81fe40ff7e .nil .nil) (.node 0x6dff81ffc0ff3e .nil .nil)) (.node 0x6dff81fe40ff7b
    (.node 0x6dff81ffc0efd7 .nil .nil) (.node 0x6dff81fe40f7b9 .nil .nil))))
    (.node 0x6dff81ffc0ff7f (.node 0x6dff81ffc0ff3b (.node 0x6dff81fe40ff7f
    (.node 0x6dff81fe40ff7f .nil .nil) (.node 0x6dff81ffc0efd6 .nil .nil)) (.node 0x6dff81fe40ff7a
    (.node 0x6dff81ffc0ff7f .nil .nil) (.node 0x6dff81fe40fffb .nil .nil)))
    (.node 0x6dff81ffc0ff3f (.node 0x6dff81fe40f7fd (.node 0x6dff81fe40ff7e .nil .nil)
    (.node 0x6dff81fe40f63c .nil .nil)) (.node 0x6dff81fe40f738 (.node 0x6dff81ffc0ffff .nil .nil)
    (.node 0x6dff81fe40f7fd .nil .nil)))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b31 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 94) (movR32M32LowEffect (π.pc code 94) 0 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 94) (ForAllInputs (DataLoadPre (π.pc code 94) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 94) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 94) 0 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 95) (orAlImm8Effect (π.pc code 95) 0x80) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 95) (fun s => s.RIP = (π.pc code 95)) (orAlImm8Effect (π.pc code 95) 0x80) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 96) (ForAllInputs (DataStorePre (π.pc code 96) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 96) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 96) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[57, 3]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b30 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 30)) 55⟩ { target := .local 31, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b29 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 89) (orR8Imm8NoRexEffect (π.pc code 89) 3 4 0x4) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 89) (fun s => s.RIP = (π.pc code 89)) (orR8Imm8NoRexEffect (π.pc code 89) 3 4 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 90) (movR32Imm32Effect (π.pc code 90) 5 6 0x4) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 90) (fun s => s.RIP = (π.pc code 90)) (movR32Imm32Effect (π.pc code 90) 5 6 0x4) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 91) (movsxdR64R32Effect (π.pc code 91) 3 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 91) (fun s => s.RIP = (π.pc code 91)) (movsxdR64R32Effect (π.pc code 91) 3 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 92) (movR64R64Effect (π.pc code 92) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 62) (.exec (π.pc code 92) (fun s => s.RIP = (π.pc code 92)) (movR64R64Effect (π.pc code 92) 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 30, RegMap.args [(0, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b28 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 87) (testR8Imm8NoRexEffect (π.pc code 87) 3 4 0x4) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 87) (fun s => s.RIP = (π.pc code 87)) (testR8Imm8NoRexEffect (π.pc code 87) 3 4 0x4) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 31, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 29, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b27 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 27)) 55⟩ { target := .local 28, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b26 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 82) (movR32Imm32Effect (π.pc code 82) 6 8 0x48) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 82) (fun s => s.RIP = (π.pc code 82)) (movR32Imm32Effect (π.pc code 82) 6 8 0x48) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 83) (movsxdR64R32Effect (π.pc code 83) 3 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 83) (fun s => s.RIP = (π.pc code 83)) (movsxdR64R32Effect (π.pc code 83) 3 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 84) (movR32Imm32Effect (π.pc code 84) 5 6 0x3) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 84) (fun s => s.RIP = (π.pc code 84)) (movR32Imm32Effect (π.pc code 84) 5 6 0x3) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 85) (movR64R64Effect (π.pc code 85) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 85) (fun s => s.RIP = (π.pc code 85)) (movR64R64Effect (π.pc code 85) 0 8) (Reg.operands [.gpr 8] [])) #v[55]
    (.terminate (.br ⟨.local 27, RegMap.args [(0, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 59), (7, 57), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b25 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 76) (xorR32R32Effect (π.pc code 76) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (xorR32R32Effect (π.pc code 76) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 77) (cmpM8Imm8Effect (π.pc code 77) 4 (.base 5 (.d8 0x0)) 0x72) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 77) (ForAllInputs (DataLoadPre (π.pc code 77) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 77) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 77) 4 (.base 5 (.d8 0x0)) 0x72) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 78) (atFlags (condHolds 4) (setccR8Effect (π.pc code 78) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 0))) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 78) (fun s => s.RIP = (π.pc code 78)) (atFlags (condHolds 4) (setccR8Effect (π.pc code 78) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[55, 57]
    (.letOp (n := 61) (.out (π.pc code 79) (leaR32Effect (π.pc code 79) 7 0 (.abs (some 0) 2 0x4)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 79) (fun s => s.RIP = (π.pc code 79)) (leaR32Effect (π.pc code 79) 7 0 (.abs (some 0) 2 0x4)) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 80) (ForAllInputs (DataStorePre (π.pc code 80) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 80) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 80) 0 (.base 3 .none)) (Reg.operands [.gpr 0, .gpr 3] [])) #v[61, 3]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b24 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 74) (xorR32R32Effect (π.pc code 74) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (xorR32R32Effect (π.pc code 74) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 21, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 73) (ForAllInputs (DataStorePre (π.pc code 73) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 73) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 73) 6 (.base 0 .none) 0x16) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 73)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 72) (ForAllInputs (DataPushPre (π.pc code 72))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 73)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 73⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 23, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 67) (addR64Imm8Effect (π.pc code 67) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (addR64Imm8Effect (π.pc code 67) 4 0x10) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 68) (popR64Effect (π.pc code 68) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 68) (popR64Effect (π.pc code 68) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 68) (ForAllInputs (DataPopPre (π.pc code 68))) (popR64Effect (π.pc code 68) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 69) (popR64Effect (π.pc code 69) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 69) (popR64Effect (π.pc code 69) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 69) (ForAllInputs (DataPopPre (π.pc code 69))) (popR64Effect (π.pc code 69) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 70) (popR64Effect (π.pc code 70) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 70) (popR64Effect (π.pc code 70) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 70) (ForAllInputs (DataPopPre (π.pc code 70))) (popR64Effect (π.pc code 70) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 71) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[64]
    (.letOp (n := 67) (.out (π.pc code 71) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 71) (ForAllInputs (DataRetPre (π.pc code 71))) (retEffect) (Reg.operands [.gpr 4] [])) #v[64]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 67), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69) (some ⟨66, by decide⟩))))))))))))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (movR64R64Effect (π.pc code 65) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (movR64R64Effect (π.pc code 65) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 66) (callEffect (fun _ => (π.sym "__ofl_add")) (π.pc code 67)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 66) (ForAllInputs (DataPushPre (π.pc code 66))) (callEffect (fun _ => (π.sym "__ofl_add")) (π.pc code 67)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 67⟩) #v[]
    (.terminate (.call ⟨.fn "__ofl_add", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 21, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 64) (ForAllInputs (DataStorePre (π.pc code 64) (fun s => AddrMode.addr (.base 3 (.d32 0x8c)) s ((π.pc code 64) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 64) 10 (.base 3 (.d32 0x8c)) 0xffffffff) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (leaR64Effect (π.pc code 53) 0 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (leaR64Effect (π.pc code 53) 0 (.rip (π.rel32 code 6))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 54) (cmpM8Imm8Effect (π.pc code 54) 7 (.rip (π.rel32 code 7)) 0x0) (EffectPart.reads (.flag .ZF) [] []) (.flag .ZF)) #v[]
    (.letOp (n := 58) (.exec (π.pc code 54) (ForAllInputs (DataLoadPre (π.pc code 54) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 54) + BitVec.ofNat 64 7)) 1)) (cmpM8Imm8Effect (π.pc code 54) 7 (.rip (π.rel32 code 7)) 0x0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 55) (movqXmmM64Effect (π.pc code 55) 8 0 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 55) (ForAllInputs (DataLoadPre (π.pc code 55) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 55) + BitVec.ofNat 64 8)) 8)) (movqXmmM64Effect (π.pc code 55) 8 0 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 56) (movqXmmR64Effect (π.pc code 56) 5 1 0) (EffectPart.reads (.reg (.xmm 1)) [.gpr 0] []) (.reg (.xmm 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (movqXmmR64Effect (π.pc code 56) 5 1 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 57) (leaR64Effect (π.pc code 57) 0 (.rip (π.rel32 code 9))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (leaR64Effect (π.pc code 57) 0 (.rip (π.rel32 code 9))) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.exec (π.pc code 58) (ForAllInputs (DataStorePre (π.pc code 58) (fun s => AddrMode.addr (.base 3 (.d8 0x50)) s ((π.pc code 58) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 58) 0 (.base 3 (.d8 0x50))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[63, 3]
    (.letOp (n := 66) (.out (π.pc code 59) (punpcklqdqXmmXmmEffect (π.pc code 59) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1] []) (.reg (.xmm 0))) #v[59, 61]
    (.letOp (n := 67) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (punpcklqdqXmmXmmEffect (π.pc code 59) 4 0 1) (Reg.operands [.xmm 0, .xmm 1] [])) #v[59, 61]
    (.letOp (n := 68) (.out (π.pc code 60) (leaR64Effect (π.pc code 60) 0 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 69) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (leaR64Effect (π.pc code 60) 0 (.rip (π.rel32 code 10))) (Reg.operands [] [])) #v[]
    (.letOp (n := 70) (.exec (π.pc code 61) (ForAllInputs (DataStorePre (π.pc code 61) (fun s => AddrMode.addr (.base 3 (.d8 0x18)) s ((π.pc code 61) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 61) 0 (.base 3 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 3] [])) #v[68, 3]
    (.letOp (n := 71) (.exec (π.pc code 62) (ForAllInputs (DataStorePre (π.pc code 62) (fun s => AddrMode.addr (.base 3 (.d8 0x40)) s ((π.pc code 62) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 62) 4 0 (.base 3 (.d8 0x40))) (Reg.operands [.xmm 0, .gpr 3] [])) #v[66, 3]
    (.letOp (n := 72) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 72) ⟨.local 20, RegMap.args [(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 66), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 19, RegMap.args [(0, 68), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 66), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 52) (ForAllInputs (DataStorePre (π.pc code 52) (fun s => AddrMode.addr (.base 3 (.d32 0x90)) s ((π.pc code 52) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 52) 10 (.base 3 (.d32 0x90)) 0xa) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 18, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (testR64R64Effect (π.pc code 50) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (testR64R64Effect (π.pc code 50) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b15 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 15)) 55⟩ { target := .local 16, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movsxdR64R32Effect (π.pc code 45) 3 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movsxdR64R32Effect (π.pc code 45) 3 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 46) (leaR64Effect (π.pc code 46) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (leaR64Effect (π.pc code 46) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 47) (movR32Imm32Effect (π.pc code 47) 5 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR32Imm32Effect (π.pc code 47) 5 0 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 48) (movR32Imm32Effect (π.pc code 48) 5 6 0x5413) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR32Imm32Effect (π.pc code 48) 5 6 0x5413) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (leaR64Effect (π.pc code 38) 2 (.base 3 (.d32 0xf0))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (leaR64Effect (π.pc code 38) 2 (.base 3 (.d32 0xf0))) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.exec (π.pc code 39) (ForAllInputs (DataStorePre (π.pc code 39) (fun s => AddrMode.addr (.base 3 (.d8 0x78)) s ((π.pc code 39) + BitVec.ofNat 64 4)) 4)) (movM32R32Effect (π.pc code 39) 12 (.base 3 (.d8 0x78))) (Reg.operands [.gpr 12, .gpr 3] [])) #v[12, 3]
    (.letOp (n := 58) (.exec (π.pc code 40) (ForAllInputs (DataStorePre (π.pc code 40) (fun s => AddrMode.addr (.base 3 (.d8 0x58)) s ((π.pc code 40) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 40) 2 (.base 3 (.d8 0x58))) (Reg.operands [.gpr 2, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.exec (π.pc code 41) (ForAllInputs (DataStorePre (π.pc code 41) (fun s => AddrMode.addr (.base 3 (.d8 0x60)) s ((π.pc code 41) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 41) (.base 3 (.d8 0x60)) 0x400) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 42) (ForAllInputs (DataStorePre (π.pc code 42) (fun s => AddrMode.addr (.base 3 (.d32 0x90)) s ((π.pc code 42) + BitVec.ofNat 64 10)) 4)) (movM32Imm32Effect (π.pc code 42) 10 (.base 3 (.d32 0x90)) 0xffffffff) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 43) (testAlImm8Effect (π.pc code 43) 0x8) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 62) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (testAlImm8Effect (π.pc code 43) 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR32M32LowEffect (π.pc code 37) 0 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 37) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 37) 0 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 13, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (cmpM8Imm8Effect (π.pc code 35) 4 (.base 5 (.d8 0x0)) 0x61) (EffectPart.reads (.flag .ZF) [.gpr 5] []) (.flag .ZF)) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.base 5 (.d8 0x0)) s ((π.pc code 35) + BitVec.ofNat 64 4)) 1)) (cmpM8Imm8Effect (π.pc code 35) 4 (.base 5 (.d8 0x0)) 0x61) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 26, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 12, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b10 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 10)) 55⟩ { target := .local 11, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movsxdR64R32Effect (π.pc code 30) 3 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movsxdR64R32Effect (π.pc code 30) 3 7 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 31) (movR32Imm32Effect (π.pc code 31) 5 0 0x48) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR32Imm32Effect (π.pc code 31) 5 0 0x48) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 32) (movR32Imm32Effect (π.pc code 32) 5 6 0x2) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (movR32Imm32Effect (π.pc code 32) 5 6 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 33) (movR32Imm32Effect (π.pc code 33) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR32Imm32Effect (π.pc code 33) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (testR64R64Effect (π.pc code 28) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (testR64R64Effect (π.pc code 28) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (movR32Imm32Effect (π.pc code 25) 5 6 0x65) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (movR32Imm32Effect (π.pc code 25) 5 6 0x65) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 26) (movR64R64Effect (π.pc code 26) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (movR64R64Effect (π.pc code 26) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 27) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 28)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 27) (ForAllInputs (DataPushPre (π.pc code 27))) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 28)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 28⟩) #v[]
    (.terminate (.call ⟨.fn "strchr", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (testR64R64Effect (π.pc code 23) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (testR64R64Effect (π.pc code 23) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 25, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR32Imm32Effect (π.pc code 20) 5 6 0x2b) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32Imm32Effect (π.pc code 20) 5 6 0x2b) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 7 5) (EffectPart.reads (.reg (.gpr 7)) [.gpr 5] []) (.reg (.gpr 7))) #v[5]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 7 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 59) (.out (π.pc code 22) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 23)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 22) (ForAllInputs (DataPushPre (π.pc code 22))) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 23)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 23⟩) #v[]
    (.terminate (.call ⟨.fn "strchr", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (xorR32R32Effect (π.pc code 16) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (xorR32R32Effect (π.pc code 16) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 17) (movR64R64Effect (π.pc code 17) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 59) (.out (π.pc code 18) (movR32Imm32Effect (π.pc code 18) 5 2 0xe8) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR32Imm32Effect (π.pc code 18) 5 2 0xe8) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "memset")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "memset")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "memset", RegMap.args [(0, 0), (1, 1), (2, 59), (3, 3), (4, 61), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 5, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movR64R64Effect (π.pc code 13) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movR64R64Effect (π.pc code 13) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 14) (testR64R64Effect (π.pc code 14) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (testR64R64Effect (π.pc code 14) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 24, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (movR32Imm32Effect (π.pc code 11) 5 7 0x4f0) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR32Imm32Effect (π.pc code 11) 5 7 0x4f0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 12) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 13)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 12) (ForAllInputs (DataPushPre (π.pc code 12))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 13)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 13⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (testR64R64Effect (π.pc code 9) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (testR64R64Effect (π.pc code 9) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32R32Effect (π.pc code 1) 3 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 7] []) (.reg (.gpr 12))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 3 12 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (leaR64Effect (π.pc code 2) 7 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (leaR64Effect (π.pc code 2) 7 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[55, 5]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 5 6) (EffectPart.reads (.reg (.gpr 5)) [.gpr 6] []) (.reg (.gpr 5))) #v[6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 5 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[61, 3]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[61, 3]
    (.letOp (n := 67) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x10) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x10) (Reg.operands [.gpr 4] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 7) (movsxR32M8Effect (π.pc code 7) 3 6 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 7) + BitVec.ofNat 64 3)) 1)) (movsxR32M8Effect (π.pc code 7) 3 6 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 71) (.out (π.pc code 8) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 9)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 8) (ForAllInputs (DataPushPre (π.pc code 8))) (callEffect (fun _ => (π.sym "strchr")) (π.pc code 9)) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 73) (.const ⟨64, π.pc code 9⟩) #v[]
    (.terminate (.call ⟨.fn "strchr", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 71), (5, 63), (6, 69), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 74⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 73) }))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) (.node
    (b31 π) .nil .nil) .nil) (.node (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil)
    (.node (b27 π) .nil .nil))) (.node (b5 π) (.node (b9 π) (.node (b17 π) .nil .nil) (.node
    (b25 π) .nil .nil)) (.node (b13 π) (.node (b21 π) .nil .nil) (.node (b29 π) .nil .nil))))
    (.node (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) (.node (b24 π) .nil .nil))
    (.node (b12 π) (.node (b20 π) .nil .nil) (.node (b28 π) .nil .nil))) (.node (b6 π) (.node
    (b10 π) (.node (b18 π) .nil .nil) (.node (b26 π) .nil .nil)) (.node (b14 π) (.node
    (b22 π) .nil .nil) (.node (b30 π) .nil .nil)))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__fdopen", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40eba1 : Nat := 0
noncomputable abbrev block_0x40ebbe : Nat := 1
noncomputable abbrev block_0x40ebc7 : Nat := 2
noncomputable abbrev block_0x40ebd1 : Nat := 3
noncomputable abbrev block_0x40ebdd : Nat := 4
noncomputable abbrev block_0x40ebec : Nat := 5
noncomputable abbrev block_0x40ebf9 : Nat := 6
noncomputable abbrev block_0x40ec02 : Nat := 7
noncomputable abbrev block_0x40ec0f : Nat := 8
noncomputable abbrev block_0x40ec14 : Nat := 9
noncomputable abbrev block_0x40ec26 : Nat := 10
noncomputable abbrev block_0x40ec28 : Nat := 11
noncomputable abbrev block_0x40ec32 : Nat := 12
noncomputable abbrev block_0x40ec34 : Nat := 13
noncomputable abbrev block_0x40ec59 : Nat := 14
noncomputable abbrev block_0x40ec6b : Nat := 15
noncomputable abbrev block_0x40ec6d : Nat := 16
noncomputable abbrev block_0x40ec72 : Nat := 17
noncomputable abbrev block_0x40ec7c : Nat := 18
noncomputable abbrev block_0x40ecb7 : Nat := 19
noncomputable abbrev block_0x40ecc1 : Nat := 20
noncomputable abbrev block_0x40ecc9 : Nat := 21
noncomputable abbrev block_0x40ecd2 : Nat := 22
noncomputable abbrev block_0x40ecd7 : Nat := 23
noncomputable abbrev block_0x40ecdd : Nat := 24
noncomputable abbrev block_0x40ece1 : Nat := 25
noncomputable abbrev block_0x40ecf8 : Nat := 26
noncomputable abbrev block_0x40ed09 : Nat := 27
noncomputable abbrev block_0x40ed0b : Nat := 28
noncomputable abbrev block_0x40ed10 : Nat := 29
noncomputable abbrev block_0x40ed1e : Nat := 30
noncomputable abbrev block_0x40ed20 : Nat := 31

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 32 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 32 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__fdopen
