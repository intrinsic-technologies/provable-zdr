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
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__stdio_write

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x57, 0x48, 0x89, 0xD1, 0x49, 0x89, 0xFF, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x55, 0x53,
    0x48, 0x83, 0xEC, 0x38, 0x48, 0x8B, 0x47, 0x28, 0x48, 0x89, 0x54, 0x24, 0x08, 0x48, 0x8B, 0x57,
    0x38, 0x48, 0x89, 0x74, 0x24, 0x20, 0x48, 0x29, 0xD0, 0x48, 0x89, 0x54, 0x24, 0x10, 0x48, 0x89,
    0x44, 0x24, 0x18, 0x4C, 0x8D, 0x34, 0x08, 0x48, 0x89, 0x4C, 0x24, 0x28, 0x74, 0x15, 0xBB, 0x02,
    0x00, 0x00, 0x00, 0x4C, 0x8D, 0x6C, 0x24, 0x10, 0x48, 0x63, 0xEB, 0x41, 0xBC, 0x14, 0x00, 0x00,
    0x00, 0xEB, 0x74, 0xBB, 0x01, 0x00, 0x00, 0x00, 0x4C, 0x8D, 0x6C, 0x24, 0x20, 0xEB, 0xE9, 0x49,
    0x8B, 0x47, 0x58, 0x49, 0x8B, 0x4F, 0x60, 0x48, 0x01, 0xC1, 0x66, 0x48, 0x0F, 0x6E, 0xC8, 0x49,
    0x89, 0x47, 0x38, 0x48, 0x8B, 0x44, 0x24, 0x08, 0x66, 0x48, 0x0F, 0x6E, 0xC1, 0x66, 0x0F, 0x6C,
    0xC1, 0x41, 0x0F, 0x11, 0x47, 0x20, 0x48, 0x83, 0xC4, 0x38, 0x5B, 0x5D, 0x41, 0x5C, 0x41, 0x5D,
    0x41, 0x5E, 0x41, 0x5F, 0xC3, 0x66, 0x0F, 0xEF, 0xC0, 0x41, 0x83, 0x0F, 0x20, 0x31, 0xC0, 0x49,
    0xC7, 0x47, 0x38, 0x00, 0x00, 0x00, 0x00, 0x41, 0x0F, 0x11, 0x47, 0x20, 0x83, 0xFB, 0x02, 0x74,
    0xD5, 0x48, 0x8B, 0x44, 0x24, 0x08, 0x49, 0x2B, 0x45, 0x08, 0xEB, 0xCA, 0x48, 0x29, 0xC2, 0x49,
    0x01, 0x45, 0x00, 0x49, 0x89, 0x55, 0x08, 0x49, 0x63, 0x7F, 0x78, 0x4C, 0x89, 0xE0, 0x4C, 0x89,
    0xEE, 0x48, 0x89, 0xEA, 0x0F, 0x05, 0x48, 0x89, 0xC7, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x39,
    0xC6, 0x0F, 0x84, 0x78, 0xFF, 0xFF, 0xFF, 0x48, 0x85, 0xC0, 0x78, 0xA9, 0x49, 0x8B, 0x55, 0x08,
    0x49, 0x29, 0xC6, 0x48, 0x39, 0xC2, 0x73, 0xC4, 0x83, 0xEB, 0x01, 0x48, 0x29, 0xD0, 0x49, 0x83,
    0xC5, 0x10, 0x49, 0x8B, 0x55, 0x08, 0x48, 0x63, 0xEB, 0xEB, 0xB1]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 3), (0x8, 2), (0xa, 2), (0xc, 2), (0xe, 1), (0xf, 1),
    (0x10, 4), (0x14, 4), (0x18, 5), (0x1d, 4), (0x21, 5), (0x26, 3), (0x29, 5), (0x2e, 5),
    (0x33, 4), (0x37, 5), (0x3c, 2), (0x3e, 5), (0x43, 5), (0x48, 3), (0x4b, 6), (0x51, 2),
    (0x53, 5), (0x58, 5), (0x5d, 2), (0x5f, 4), (0x63, 4), (0x67, 3), (0x6a, 5), (0x6f, 4),
    (0x73, 5), (0x78, 5), (0x7d, 4), (0x81, 5), (0x86, 4), (0x8a, 1), (0x8b, 1), (0x8c, 2),
    (0x8e, 2), (0x90, 2), (0x92, 2), (0x94, 1), (0x95, 4), (0x99, 4), (0x9d, 2), (0x9f, 8),
    (0xa7, 5), (0xac, 3), (0xaf, 2), (0xb1, 5), (0xb6, 4), (0xba, 2), (0xbc, 3), (0xbf, 4),
    (0xc3, 4), (0xc7, 4), (0xcb, 3), (0xce, 3), (0xd1, 3), (0xd4, 2), (0xd6, 3), (0xd9, 5),
    (0xde, 3), (0xe1, 6), (0xe7, 3), (0xea, 2), (0xec, 4), (0xf0, 3), (0xf3, 3), (0xf6, 2),
    (0xf8, 3), (0xfb, 3), (0xfe, 4), (0x102, 4), (0x106, 3), (0x109, 2)]
  relocs := [⟨0xda, .plt32, "__syscall_ret", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x8 (.node 0xf (.node 0x2e (.node 0x6f
    (.node 0xd9 .nil .nil) .nil) (.node 0x9f .nil .nil)) (.node 0x51 (.node 0x8c
    (.node 0xf6 .nil .nil) .nil) (.node 0xbf .nil .nil))) (.node 0x1d (.node 0x3e (.node 0x81
    (.node 0xea .nil .nil) .nil) (.node 0xb1 .nil .nil)) (.node 0x5f (.node 0x94
    (.node 0x102 .nil .nil) .nil) (.node 0xce .nil .nil)))) (.node 0xc (.node 0x14 (.node 0x37
    (.node 0x78 (.node 0xe1 .nil .nil) .nil) (.node 0xac .nil .nil)) (.node 0x58 (.node 0x90
    (.node 0xfb .nil .nil) .nil) (.node 0xc7 .nil .nil))) (.node 0x26 (.node 0x48 (.node 0x8a
    (.node 0xf0 .nil .nil) .nil) (.node 0xba .nil .nil)) (.node 0x67 (.node 0x99
    (.node 0x109 .nil .nil) .nil) (.node 0xd4 .nil .nil))))) (.node 0x5 (.node 0xa (.node 0x10
    (.node 0x33 (.node 0x73 (.node 0xde .nil .nil) .nil) (.node 0xa7 .nil .nil)) (.node 0x53
    (.node 0x8e (.node 0xf8 .nil .nil) .nil) (.node 0xc3 .nil .nil))) (.node 0x21 (.node 0x43
    (.node 0x86 (.node 0xec .nil .nil) .nil) (.node 0xb6 .nil .nil)) (.node 0x63 (.node 0x95
    (.node 0x106 .nil .nil) .nil) (.node 0xd1 .nil .nil)))) (.node 0xe (.node 0x18 (.node 0x3c
    (.node 0x7d (.node 0xe7 .nil .nil) .nil) (.node 0xaf .nil .nil)) (.node 0x5d (.node 0x92
    (.node 0xfe .nil .nil) .nil) (.node 0xcb .nil .nil))) (.node 0x29 (.node 0x4b (.node 0x8b
    (.node 0xf3 .nil .nil) .nil) (.node 0xbc .nil .nil)) (.node 0x6a (.node 0x9d .nil .nil)
    (.node 0xd6 .nil .nil))))))
  firsts := (.node 0x0 (.node 0xa (.node 0x15 (.node 0x2c (.node 0x44 .nil .nil) .nil)
    (.node 0x3d .nil .nil)) (.node 0x1b (.node 0x36 .nil .nil) (.node 0x40 .nil .nil)))
    (.node 0x13 (.node 0x18 (.node 0x33 (.node 0x48 .nil .nil) .nil) (.node 0x3e .nil .nil))
    (.node 0x24 (.node 0x39 .nil .nil) (.node 0x42 .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (.node [1, 2, 1, 3, 1, 1, 2, 1, 1] (.node [2, 2, 0]
    (.node [2, 1, 2, 1, 1, 2, 1] (.node [2, 2, 2, 1] .nil .nil) .nil) (.node [0] .nil .nil))
    (.node [2, 2, 2, 2, 1, 2, 2, 2, 1] (.node [2, 1, 1] .nil .nil) (.node [2, 1] .nil .nil)))
    (.node [2, 2] (.node [2, 2, 0] (.node [2, 2, 0] (.node [2, 2, 2, 2, 2, 0] .nil .nil) .nil)
    (.node [2, 3] .nil .nil)) (.node [2, 3, 3, 3, 3, 3, 3, 3] (.node [2, 2, 2, 2] .nil .nil)
    (.node [2, 1] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fc (.node 0x6c00807fc083d7 (.node 0x6c00807fc0e318 (.node 0x6dff81ffc0afde
    (.node 0x6c00807fc0f339 .nil .nil) .nil) (.node 0x6c00807fc0f3fd .nil .nil))
    (.node 0x6dff81fe408fd4 (.node 0x6c00807fc0f33d .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))) (.node 0x6c00807fc0c310 (.node 0x6c00807fc0c310
    (.node 0x6dff81ffc02fd6 (.node 0x6c00807fc0f31d .nil .nil) .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil)) (.node 0x6dff81ffc00fd7 (.node 0x6c00807fc0f338 .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 72) (subR32Imm8Effect (π.pc code 72) 3 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 72) (fun s => s.RIP = (π.pc code 72)) (subR32Imm8Effect (π.pc code 72) 3 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 73) (subR64R64Effect (π.pc code 73) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 2]
    (.letOp (n := 58) (.exec (π.pc code 73) (fun s => s.RIP = (π.pc code 73)) (subR64R64Effect (π.pc code 73) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 59) (.out (π.pc code 74) (addR64Imm8Effect (π.pc code 74) 13 0x10) (EffectPart.reads (.reg (.gpr 13)) [.gpr 13] []) (.reg (.gpr 13))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 74) (fun s => s.RIP = (π.pc code 74)) (addR64Imm8Effect (π.pc code 74) 13 0x10) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 75) (movR64M64Effect (π.pc code 75) 2 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 75) (ForAllInputs (DataLoadPre (π.pc code 75) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 75) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 75) 2 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 76) (movsxdR64R32Effect (π.pc code 76) 3 5 3) (EffectPart.reads (.reg (.gpr 5)) [.gpr 3] []) (.reg (.gpr 5))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 76) (fun s => s.RIP = (π.pc code 76)) (movsxdR64R32Effect (π.pc code 76) 3 5 3) (Reg.operands [.gpr 3] [])) #v[55]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 57), (2, 61), (3, 55), (4, 4), (5, 63), (8, 8), (9, 9), (12, 12), (13, 59), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 68) (movR64M64Effect (π.pc code 68) 2 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 13] []) (.reg (.gpr 2))) #v[13]
    (.letOp (n := 56) (.exec (π.pc code 68) (ForAllInputs (DataLoadPre (π.pc code 68) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 68) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 68) 2 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 57) (.out (π.pc code 69) (subR64R64Effect (π.pc code 69) 14 0) (EffectPart.reads (.reg (.gpr 14)) [.gpr 14, .gpr 0] []) (.reg (.gpr 14))) #v[14, 0]
    (.letOp (n := 58) (.exec (π.pc code 69) (fun s => s.RIP = (π.pc code 69)) (subR64R64Effect (π.pc code 69) 14 0) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 59) (.out (π.pc code 70) (cmpR64R64Effect (π.pc code 70) 2 0) (EffectPart.reads (.flag .CF) [.gpr 2, .gpr 0] []) (.flag .CF)) #v[55, 0]
    (.letOp (n := 60) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (cmpR64R64Effect (π.pc code 70) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 61) (.pure (condOp 3)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 9, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 57), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 16, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 57), (15, 15), (16, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (testR64R64Effect (π.pc code 66) 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 66) (fun s => s.RIP = (π.pc code 66)) (testR64R64Effect (π.pc code 66) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (cmpR64R64Effect (π.pc code 64) 14 0) (EffectPart.reads (.flag .ZF) [.gpr 14, .gpr 0] []) (.flag .ZF)) #v[14, 0]
    (.letOp (n := 56) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (cmpR64R64Effect (π.pc code 64) 14 0) (Reg.operands [.gpr 14, .gpr 0] [])) #v[14, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (movR64R64Effect (π.pc code 62) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (movR64R64Effect (π.pc code 62) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 63) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 64)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 63) (ForAllInputs (DataPushPre (π.pc code 63))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 64)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 64⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 13, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b11 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 11)) 55⟩ { target := .local 12, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (movsxdR64M32Effect (π.pc code 57) 4 7 (.base 15 (.d8 0x78))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 15] []) (.reg (.gpr 7))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 57) (ForAllInputs (DataLoadPre (π.pc code 57) (fun s => AddrMode.addr (.base 15 (.d8 0x78)) s ((π.pc code 57) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 57) 4 7 (.base 15 (.d8 0x78))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 58) (movR64R64Effect (π.pc code 58) 0 12) (EffectPart.reads (.reg (.gpr 0)) [.gpr 12] []) (.reg (.gpr 0))) #v[12]
    (.letOp (n := 58) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR64R64Effect (π.pc code 58) 0 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 59) (.out (π.pc code 59) (movR64R64Effect (π.pc code 59) 6 13) (EffectPart.reads (.reg (.gpr 6)) [.gpr 13] []) (.reg (.gpr 6))) #v[13]
    (.letOp (n := 60) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (movR64R64Effect (π.pc code 59) 6 13) (Reg.operands [.gpr 13] [])) #v[13]
    (.letOp (n := 61) (.out (π.pc code 60) (movR64R64Effect (π.pc code 60) 2 5) (EffectPart.reads (.reg (.gpr 2)) [.gpr 5] []) (.reg (.gpr 2))) #v[5]
    (.letOp (n := 62) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (movR64R64Effect (π.pc code 60) 2 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 57), (2, 61), (3, 3), (4, 4), (5, 5), (6, 59), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 54) (subR64R64Effect (π.pc code 54) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[2, 0]
    (.letOp (n := 56) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (subR64R64Effect (π.pc code 54) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 0]
    (.letOp (n := 57) (.exec (π.pc code 55) (ForAllInputs (DataRmwPre (π.pc code 55) (fun s => AddrMode.addr (.base 13 (.d8 0x0)) s ((π.pc code 55) + BitVec.ofNat 64 4)) 8)) (addMREffect (π.pc code 55) 4 64 0 (.base 13 (.d8 0x0))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[0, 13]
    (.letOp (n := 58) (.exec (π.pc code 56) (ForAllInputs (DataStorePre (π.pc code 56) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 56) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 56) 2 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 13] [])) #v[55, 13]
    (.terminate (.br ⟨.local 10, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (movR64M64Effect (π.pc code 51) 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 51) (ForAllInputs (DataLoadPre (π.pc code 51) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 51) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 51) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 52) (subR64M64Effect (π.pc code 52) 0 (.base 13 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 13] []) (.reg (.gpr 0))) #v[55, 13]
    (.letOp (n := 58) (.exec (π.pc code 52) (ForAllInputs (DataLoadPre (π.pc code 52) (fun s => AddrMode.addr (.base 13 (.d8 0x8)) s ((π.pc code 52) + BitVec.ofNat 64 4)) 8)) (subR64M64Effect (π.pc code 52) 0 (.base 13 (.d8 0x8))) (Reg.operands [.gpr 0, .gpr 13] [])) #v[55, 13]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 57), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (pxorXmmXmmEffect (π.pc code 44) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (pxorXmmXmmEffect (π.pc code 44) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.exec (π.pc code 45) (ForAllInputs (DataRmwPre (π.pc code 45) (fun s => AddrMode.addr (.base 15 .none) s ((π.pc code 45) + BitVec.ofNat 64 4)) 4)) (orMImm8Effect (π.pc code 45) 4 32 (.base 15 .none) 0x20) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 58) (.out (π.pc code 46) (xorR32R32Effect (π.pc code 46) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (xorR32R32Effect (π.pc code 46) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.exec (π.pc code 47) (ForAllInputs (DataStorePre (π.pc code 47) (fun s => AddrMode.addr (.base 15 (.d8 0x38)) s ((π.pc code 47) + BitVec.ofNat 64 8)) 8)) (movM64Imm32Effect (π.pc code 47) (.base 15 (.d8 0x38)) 0x0) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 61) (.exec (π.pc code 48) (ForAllInputs (DataStorePre (π.pc code 48) (fun s => AddrMode.addr (.base 15 (.d8 0x20)) s ((π.pc code 48) + BitVec.ofNat 64 5)) 16)) (movupsM128XmmEffect (π.pc code 48) 5 0 (.base 15 (.d8 0x20))) (Reg.operands [.xmm 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 62) (.out (π.pc code 49) (cmpR32Imm8Effect (π.pc code 49) 3 3 0x2) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 63) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (cmpR32Imm8Effect (π.pc code 49) 3 3 0x2) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 6, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 62), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 8, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (15, 15), (19, 62), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 36) (addR64Imm8Effect (π.pc code 36) 4 0x38) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (addR64Imm8Effect (π.pc code 36) 4 0x38) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[55]
    (.letOp (n := 58) (.out (π.pc code 37) (popR64Effect (π.pc code 37) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 37) (ForAllInputs (DataPopPre (π.pc code 37))) (popR64Effect (π.pc code 37) 1 3) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 60) (.out (π.pc code 38) (popR64Effect (π.pc code 38) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 38) (popR64Effect (π.pc code 38) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 38) (ForAllInputs (DataPopPre (π.pc code 38))) (popR64Effect (π.pc code 38) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 39) (popR64Effect (π.pc code 39) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 39) (popR64Effect (π.pc code 39) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 39) (ForAllInputs (DataPopPre (π.pc code 39))) (popR64Effect (π.pc code 39) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 40) (popR64Effect (π.pc code 40) 2 13) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[64]
    (.letOp (n := 67) (.out (π.pc code 40) (popR64Effect (π.pc code 40) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 40) (ForAllInputs (DataPopPre (π.pc code 40))) (popR64Effect (π.pc code 40) 2 13) (Reg.operands [.gpr 4] [])) #v[64]
    (.letOp (n := 69) (.out (π.pc code 41) (popR64Effect (π.pc code 41) 2 14) (EffectPart.reads (.reg (.gpr 14)) [.gpr 4] []) (.reg (.gpr 14))) #v[67]
    (.letOp (n := 70) (.out (π.pc code 41) (popR64Effect (π.pc code 41) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[67]
    (.letOp (n := 71) (.exec (π.pc code 41) (ForAllInputs (DataPopPre (π.pc code 41))) (popR64Effect (π.pc code 41) 2 14) (Reg.operands [.gpr 4] [])) #v[67]
    (.letOp (n := 72) (.out (π.pc code 42) (popR64Effect (π.pc code 42) 2 15) (EffectPart.reads (.reg (.gpr 15)) [.gpr 4] []) (.reg (.gpr 15))) #v[70]
    (.letOp (n := 73) (.out (π.pc code 42) (popR64Effect (π.pc code 42) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[70]
    (.letOp (n := 74) (.exec (π.pc code 42) (ForAllInputs (DataPopPre (π.pc code 42))) (popR64Effect (π.pc code 42) 2 15) (Reg.operands [.gpr 4] [])) #v[70]
    (.letOp (n := 75) (.out (π.pc code 43) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[73]
    (.letOp (n := 76) (.out (π.pc code 43) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[73]
    (.letOp (n := 77) (.exec (π.pc code 43) (ForAllInputs (DataRetPre (π.pc code 43))) (retEffect) (Reg.operands [.gpr 4] [])) #v[73]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 57), (4, 76), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 66), (14, 69), (15, 72), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 78) (some ⟨75, by decide⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (movR64M64Effect (π.pc code 27) 0 (.base 15 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 15] []) (.reg (.gpr 0))) #v[15]
    (.letOp (n := 56) (.exec (π.pc code 27) (ForAllInputs (DataLoadPre (π.pc code 27) (fun s => AddrMode.addr (.base 15 (.d8 0x58)) s ((π.pc code 27) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 27) 0 (.base 15 (.d8 0x58))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 57) (.out (π.pc code 28) (movR64M64Effect (π.pc code 28) 1 (.base 15 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 15] []) (.reg (.gpr 1))) #v[15]
    (.letOp (n := 58) (.exec (π.pc code 28) (ForAllInputs (DataLoadPre (π.pc code 28) (fun s => AddrMode.addr (.base 15 (.d8 0x60)) s ((π.pc code 28) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 28) 1 (.base 15 (.d8 0x60))) (Reg.operands [.gpr 15] [])) #v[15]
    (.letOp (n := 59) (.out (π.pc code 29) (addR64R64Effect (π.pc code 29) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (addR64R64Effect (π.pc code 29) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[57, 55]
    (.letOp (n := 61) (.out (π.pc code 30) (movqXmmR64Effect (π.pc code 30) 5 1 0) (EffectPart.reads (.reg (.xmm 1)) [.gpr 0] []) (.reg (.xmm 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movqXmmR64Effect (π.pc code 30) 5 1 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.base 15 (.d8 0x38)) s ((π.pc code 31) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 31) 0 (.base 15 (.d8 0x38))) (Reg.operands [.gpr 0, .gpr 15] [])) #v[55, 15]
    (.letOp (n := 64) (.out (π.pc code 32) (movR64M64Effect (π.pc code 32) 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 4] []) (.reg (.gpr 0))) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 32) + BitVec.ofNat 64 5)) 8)) (movR64M64Effect (π.pc code 32) 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 66) (.out (π.pc code 33) (movqXmmR64Effect (π.pc code 33) 5 0 1) (EffectPart.reads (.reg (.xmm 0)) [.gpr 1] []) (.reg (.xmm 0))) #v[59]
    (.letOp (n := 67) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movqXmmR64Effect (π.pc code 33) 5 0 1) (Reg.operands [.gpr 1] [])) #v[59]
    (.letOp (n := 68) (.out (π.pc code 34) (punpcklqdqXmmXmmEffect (π.pc code 34) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1] []) (.reg (.xmm 0))) #v[66, 61]
    (.letOp (n := 69) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (punpcklqdqXmmXmmEffect (π.pc code 34) 4 0 1) (Reg.operands [.xmm 0, .xmm 1] [])) #v[66, 61]
    (.letOp (n := 70) (.exec (π.pc code 35) (ForAllInputs (DataStorePre (π.pc code 35) (fun s => AddrMode.addr (.base 15 (.d8 0x20)) s ((π.pc code 35) + BitVec.ofNat 64 5)) 16)) (movupsM128XmmEffect (π.pc code 35) 5 0 (.base 15 (.d8 0x20))) (Reg.operands [.xmm 0, .gpr 15] [])) #v[68, 15]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 64), (1, 59), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (15, 15), (22, 22), (23, 68), (24, 61), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (movR32Imm32Effect (π.pc code 24) 5 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR32Imm32Effect (π.pc code 24) 5 3 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 25) (leaR64Effect (π.pc code 25) 13 (.sib 4 none 0 (.d8 0x20))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (leaR64Effect (π.pc code 25) 13 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 3, RegMap.args [(3, 55), (4, 4), (8, 8), (9, 9), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (movsxdR64R32Effect (π.pc code 21) 3 5 3) (EffectPart.reads (.reg (.gpr 5)) [.gpr 3] []) (.reg (.gpr 5))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movsxdR64R32Effect (π.pc code 21) 3 5 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 22) (movR32Imm32Effect (π.pc code 22) 6 12 0x14) (EffectPart.reads (.reg (.gpr 12)) [] []) (.reg (.gpr 12))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR32Imm32Effect (π.pc code 22) 6 12 0x14) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 10, RegMap.args [(3, 3), (4, 4), (5, 55), (8, 8), (9, 9), (12, 57), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR32Imm32Effect (π.pc code 19) 5 3 0x2) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32Imm32Effect (π.pc code 19) 5 3 0x2) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 20) (leaR64Effect (π.pc code 20) 13 (.sib 4 none 0 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 13)) [.gpr 4] []) (.reg (.gpr 13))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR64Effect (π.pc code 20) 13 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.br ⟨.local 3, RegMap.args [(3, 55), (4, 4), (8, 8), (9, 9), (13, 57), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 10) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 10) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[2, 4]
    (.letOp (n := 56) (.out (π.pc code 11) (movR64M64Effect (π.pc code 11) 2 (.base 7 (.d8 0x38))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 11) (ForAllInputs (DataLoadPre (π.pc code 11) (fun s => AddrMode.addr (.base 7 (.d8 0x38)) s ((π.pc code 11) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 11) 2 (.base 7 (.d8 0x38))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 12) (ForAllInputs (DataStorePre (π.pc code 12) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x20)) s ((π.pc code 12) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 12) 6 (.sib 4 none 0 (.d8 0x20))) (Reg.operands [.gpr 6, .gpr 4] [])) #v[6, 4]
    (.letOp (n := 59) (.out (π.pc code 13) (subR64R64Effect (π.pc code 13) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 56]
    (.letOp (n := 60) (.out (π.pc code 13) (subR64R64Effect (π.pc code 13) 0 2) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[0, 56]
    (.letOp (n := 61) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (subR64R64Effect (π.pc code 13) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 56]
    (.letOp (n := 62) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x10)) s ((π.pc code 14) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 14) 2 (.sib 4 none 0 (.d8 0x10))) (Reg.operands [.gpr 2, .gpr 4] [])) #v[56, 4]
    (.letOp (n := 63) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x18)) s ((π.pc code 15) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 15) 0 (.sib 4 none 0 (.d8 0x18))) (Reg.operands [.gpr 0, .gpr 4] [])) #v[59, 4]
    (.letOp (n := 64) (.out (π.pc code 16) (leaR64Effect (π.pc code 16) 14 (.sib 0 (some 1) 0 .none)) (EffectPart.reads (.reg (.gpr 14)) [.gpr 0, .gpr 1] []) (.reg (.gpr 14))) #v[59, 1]
    (.letOp (n := 65) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (leaR64Effect (π.pc code 16) 14 (.sib 0 (some 1) 0 .none)) (Reg.operands [.gpr 0, .gpr 1] [])) #v[59, 1]
    (.letOp (n := 66) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x28)) s ((π.pc code 17) + BitVec.ofNat 64 5)) 8)) (movM64R64Effect (π.pc code 17) 1 (.sib 4 none 0 (.d8 0x28))) (Reg.operands [.gpr 1, .gpr 4] [])) #v[1, 4]
    (.letOp (n := 67) (.pure (condOp 4)) #v[60]
    (.terminate (.condBr (Fin.last 67) ⟨.local 4, RegMap.args [(0, 59), (1, 1), (2, 56), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (14, 64), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 2, RegMap.args [(0, 59), (1, 1), (2, 56), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (14, 64), (15, 15), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 15) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 15] []) (.reg (.gpr 4))) #v[4, 15]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 15) (Reg.operands [.gpr 4, .gpr 15] [])) #v[4, 15]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 15 7) (EffectPart.reads (.reg (.gpr 15)) [.gpr 7] []) (.reg (.gpr 15))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 15 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 2 14) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 14] []) (.reg (.gpr 4))) #v[55, 14]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 2 14) (Reg.operands [.gpr 4, .gpr 14] [])) #v[55, 14]
    (.letOp (n := 63) (.out (π.pc code 4) (pushR64Effect (π.pc code 4) 2 13) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 13] []) (.reg (.gpr 4))) #v[61, 13]
    (.letOp (n := 64) (.exec (π.pc code 4) (ForAllInputs (DataPushPre (π.pc code 4))) (pushR64Effect (π.pc code 4) 2 13) (Reg.operands [.gpr 4, .gpr 13] [])) #v[61, 13]
    (.letOp (n := 65) (.out (π.pc code 5) (pushR64Effect (π.pc code 5) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[63, 12]
    (.letOp (n := 66) (.exec (π.pc code 5) (ForAllInputs (DataPushPre (π.pc code 5))) (pushR64Effect (π.pc code 5) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[63, 12]
    (.letOp (n := 67) (.out (π.pc code 6) (pushR64Effect (π.pc code 6) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[65, 5]
    (.letOp (n := 68) (.exec (π.pc code 6) (ForAllInputs (DataPushPre (π.pc code 6))) (pushR64Effect (π.pc code 6) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[65, 5]
    (.letOp (n := 69) (.out (π.pc code 7) (pushR64Effect (π.pc code 7) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[67, 3]
    (.letOp (n := 70) (.exec (π.pc code 7) (ForAllInputs (DataPushPre (π.pc code 7))) (pushR64Effect (π.pc code 7) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[67, 3]
    (.letOp (n := 71) (.out (π.pc code 8) (subR64Imm8Effect (π.pc code 8) 4 0x38) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (subR64Imm8Effect (π.pc code 8) 4 0x38) (Reg.operands [.gpr 4] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 9) (movR64M64Effect (π.pc code 9) 0 (.base 7 (.d8 0x28))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 74) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 7 (.d8 0x28)) s ((π.pc code 9) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 9) 0 (.base 7 (.d8 0x28))) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 73), (1, 57), (2, 2), (3, 3), (4, 71), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) .nil .nil)) (.node (b5 π) (.node (b9 π) .nil .nil) (.node (b13 π) .nil .nil))) (.node
    (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) .nil) (.node (b12 π) .nil .nil))
    (.node (b6 π) (.node (b10 π) .nil .nil) (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__stdio_write", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40efff : Nat := 0
noncomputable abbrev block_0x40f017 : Nat := 1
noncomputable abbrev block_0x40f03d : Nat := 2
noncomputable abbrev block_0x40f047 : Nat := 3
noncomputable abbrev block_0x40f052 : Nat := 4
noncomputable abbrev block_0x40f05e : Nat := 5
noncomputable abbrev block_0x40f085 : Nat := 6
noncomputable abbrev block_0x40f094 : Nat := 7
noncomputable abbrev block_0x40f0b0 : Nat := 8
noncomputable abbrev block_0x40f0bb : Nat := 9
noncomputable abbrev block_0x40f0c6 : Nat := 10
noncomputable abbrev block_0x40f0d3 : Nat := 11
noncomputable abbrev block_0x40f0d5 : Nat := 12
noncomputable abbrev block_0x40f0dd : Nat := 13
noncomputable abbrev block_0x40f0e6 : Nat := 14
noncomputable abbrev block_0x40f0eb : Nat := 15
noncomputable abbrev block_0x40f0f7 : Nat := 16

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 17 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 17 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__stdio_write
