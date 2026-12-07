/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comisd
import X86Proofs.Lift.Generated.Footprints.Cvtss2sd
import X86Proofs.Lift.Generated.Footprints.Cvttsd2si
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Neg
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Generated.Footprints.Xorpd
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__rem_pio2f

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x55, 0x66, 0x0F, 0x7E, 0xC5, 0x53, 0x89, 0xE8, 0x48, 0x89, 0xFB, 0x25, 0xFF, 0xFF, 0xFF, 0x7F,
    0x48, 0x83, 0xEC, 0x18, 0x3D, 0xDA, 0x0F, 0xC9, 0x4D, 0x76, 0x20, 0x3D, 0xFF, 0xFF, 0x7F, 0x7F,
    0x0F, 0x86, 0xB2, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x5C, 0xC0, 0x31, 0xC0, 0xF3, 0x0F, 0x5A, 0xC0,
    0xF2, 0x0F, 0x11, 0x03, 0x48, 0x83, 0xC4, 0x18, 0x5B, 0x5D, 0xC3, 0xF2, 0x0F, 0x10, 0x0D, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xD2, 0xF2, 0x0F, 0x10, 0x1D, 0x00, 0x00, 0x00, 0x00, 0xF3,
    0x0F, 0x5A, 0xD0, 0xF2, 0x0F, 0x10, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x59, 0xCA, 0xF2,
    0x0F, 0x58, 0xC8, 0xF2, 0x0F, 0x5C, 0xC8, 0x66, 0x0F, 0x28, 0xC2, 0x66, 0x0F, 0x28, 0xE1, 0xF2,
    0x0F, 0x2C, 0xC1, 0xF2, 0x0F, 0x59, 0xE3, 0xF2, 0x0F, 0x5C, 0xC4, 0xF2, 0x0F, 0x10, 0x25, 0x00,
    0x00, 0x00, 0x00, 0xF2, 0x0F, 0x59, 0xE1, 0xF2, 0x0F, 0x5C, 0xC4, 0xF2, 0x0F, 0x10, 0x25, 0x00,
    0x00, 0x00, 0x00, 0x66, 0x0F, 0x2F, 0xE0, 0x77, 0x17, 0x66, 0x0F, 0x2F, 0x05, 0x00, 0x00, 0x00,
    0x00, 0x76, 0x8D, 0xF2, 0x0F, 0x58, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x83, 0xC0, 0x01, 0xEB, 0x0B,
    0xF2, 0x0F, 0x5C, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x83, 0xE8, 0x01, 0xF2, 0x0F, 0x59, 0xD9, 0xF2,
    0x0F, 0x59, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x5C, 0xD3, 0xF2, 0x0F, 0x5C, 0xD1, 0x66,
    0x0F, 0x28, 0xC2, 0xE9, 0x58, 0xFF, 0xFF, 0xFF, 0x89, 0xC2, 0x66, 0x0F, 0xEF, 0xC0, 0x48, 0x8D,
    0x74, 0x24, 0x08, 0x48, 0x89, 0xE7, 0xC1, 0xEA, 0x17, 0x45, 0x31, 0xC0, 0x81, 0xEA, 0x96, 0x00,
    0x00, 0x00, 0x89, 0xD1, 0xC1, 0xE1, 0x17, 0x29, 0xC8, 0xB9, 0x01, 0x00, 0x00, 0x00, 0x66, 0x0F,
    0x6E, 0xE8, 0xF3, 0x0F, 0x5A, 0xC5, 0xF2, 0x0F, 0x11, 0x04, 0x24, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0xF2, 0x0F, 0x10, 0x44, 0x24, 0x08, 0x85, 0xED, 0x0F, 0x89, 0x12, 0xFF, 0xFF, 0xFF, 0x66, 0x0F,
    0x57, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF7, 0xD8, 0xE9, 0x03, 0xFF, 0xFF, 0xFF]
  instrs := [(0x0, 1), (0x1, 4), (0x5, 1), (0x6, 2), (0x8, 3), (0xb, 5), (0x10, 4), (0x14, 5),
    (0x19, 2), (0x1b, 5), (0x20, 6), (0x26, 4), (0x2a, 2), (0x2c, 4), (0x30, 4), (0x34, 4),
    (0x38, 1), (0x39, 1), (0x3a, 1), (0x3b, 8), (0x43, 4), (0x47, 8), (0x4f, 4), (0x53, 8),
    (0x5b, 4), (0x5f, 4), (0x63, 4), (0x67, 4), (0x6b, 4), (0x6f, 4), (0x73, 4), (0x77, 4),
    (0x7b, 8), (0x83, 4), (0x87, 4), (0x8b, 8), (0x93, 4), (0x97, 2), (0x99, 8), (0xa1, 2),
    (0xa3, 8), (0xab, 3), (0xae, 2), (0xb0, 8), (0xb8, 3), (0xbb, 4), (0xbf, 8), (0xc7, 4),
    (0xcb, 4), (0xcf, 4), (0xd3, 5), (0xd8, 2), (0xda, 4), (0xde, 5), (0xe3, 3), (0xe6, 3),
    (0xe9, 3), (0xec, 6), (0xf2, 2), (0xf4, 3), (0xf7, 2), (0xf9, 5), (0xfe, 4), (0x102, 4),
    (0x106, 5), (0x10b, 5), (0x110, 6), (0x116, 2), (0x118, 6), (0x11e, 8), (0x126, 2), (0x128, 5)]
  relocs := [⟨0x3f, .pc32, ".rodata", 2084⟩, ⟨0x4b, .pc32, ".rodata", 2100⟩,
    ⟨0x57, .pc32, ".rodata", 2092⟩, ⟨0x7f, .pc32, ".rodata", 2108⟩, ⟨0x8f, .pc32, ".rodata", 2116⟩,
    ⟨0x9d, .pc32, ".rodata", 2124⟩, ⟨0xa7, .pc32, ".rodata", 1972⟩, ⟨0xb4, .pc32, ".rodata", 1972⟩,
    ⟨0xc3, .pc32, ".rodata", 2108⟩, ⟨0x10c, .plt32, "__rem_pio2_large", (-4)⟩,
    ⟨0x122, .pc32, ".rodata", 1804⟩]
  links := []
  offsets := (.node 0x0 (.node 0x1 (.node 0x6 (.node 0x14 (.node 0x34 (.node 0x77
    (.node 0x102 .nil .nil) .nil) (.node 0xc7 .nil .nil)) (.node 0x53 (.node 0xa1
    (.node 0x128 .nil .nil) .nil) (.node 0xe6 .nil .nil))) (.node 0x26 (.node 0x3b (.node 0x8b
    (.node 0x116 .nil .nil) .nil) (.node 0xd8 .nil .nil)) (.node 0x67 (.node 0xb0 .nil .nil)
    (.node 0xf4 .nil .nil)))) (.node 0xb (.node 0x1b (.node 0x39 (.node 0x83
    (.node 0x10b .nil .nil) .nil) (.node 0xcf .nil .nil)) (.node 0x5f (.node 0xab .nil .nil)
    (.node 0xec .nil .nil))) (.node 0x2c (.node 0x47 (.node 0x97 (.node 0x11e .nil .nil) .nil)
    (.node 0xde .nil .nil)) (.node 0x6f (.node 0xbb .nil .nil) (.node 0xf9 .nil .nil)))))
    (.node 0x5 (.node 0x8 (.node 0x19 (.node 0x38 (.node 0x7b (.node 0x106 .nil .nil) .nil)
    (.node 0xcb .nil .nil)) (.node 0x5b (.node 0xa3 .nil .nil) (.node 0xe9 .nil .nil)))
    (.node 0x2a (.node 0x43 (.node 0x93 (.node 0x118 .nil .nil) .nil) (.node 0xda .nil .nil))
    (.node 0x6b (.node 0xb8 .nil .nil) (.node 0xf7 .nil .nil)))) (.node 0x10 (.node 0x20
    (.node 0x3a (.node 0x87 (.node 0x110 .nil .nil) .nil) (.node 0xd3 .nil .nil)) (.node 0x63
    (.node 0xae .nil .nil) (.node 0xf2 .nil .nil))) (.node 0x30 (.node 0x4f (.node 0x99
    (.node 0x126 .nil .nil) .nil) (.node 0xe3 .nil .nil)) (.node 0x73 (.node 0xbf .nil .nil)
    (.node 0xfe .nil .nil))))))
  firsts := (.node 0x0 (.node 0x9 (.node 0xe (.node 0x28 .nil .nil) (.node 0x42 .nil .nil))
    (.node 0x1d (.node 0x2d .nil .nil) .nil)) (.node 0xb (.node 0x13 (.node 0x2b .nil .nil)
    (.node 0x45 .nil .nil)) (.node 0x26 (.node 0x33 .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 3, 1] (.node [3, 1] (.node [1, 2, 3, 3, 3]
    (.node [3, 2, 0] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [3, 3, 3, 2, 3, 3, 2, 4, 1]
    (.node [3, 3, 3, 3, 2, 0] .nil .nil) .nil)) (.node [3, 2, 3]
    (.node [2, 2, 2, 3, 2, 3, 3, 3, 2, 2] (.node [3, 2] .nil .nil) (.node [2, 2, 0] .nil .nil))
    (.node [4, 1] (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1, 3] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffdf
    (.node 0x6dff81ff40ffdf .nil .nil) (.node 0x6dff81ff40ffff .nil .nil)) (.node 0x6dff81ffc0ffde
    (.node 0x6dff81ff40ffdf .nil .nil) .nil)) (.node 0x6dff81ffc0ffde (.node 0x6dff81f2c0ffde
    (.node 0x6dff81ff40ffdf .nil .nil) (.node 0x6dff81ffc0ffdf .nil .nil)) (.node 0x6dff81ffc0ffdf
    (.node 0x6dff81efc0fa39 .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 69) (xorpdXmmM128Effect (π.pc code 69) 8 0 (.rip (π.rel32 code 10))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 69) (ForAllInputs (DataAlignedLoadPre (π.pc code 69) (fun s => AddrMode.addr (.rip (π.rel32 code 10)) s ((π.pc code 69) + BitVec.ofNat 64 8)) 16 16)) (xorpdXmmM128Effect (π.pc code 69) 8 0 (.rip (π.rel32 code 10))) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 70) (negR32Effect (π.pc code 70) 2 0) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 70) (fun s => s.RIP = (π.pc code 70)) (negR32Effect (π.pc code 70) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 66) (movsdXmmM64Effect (π.pc code 66) 6 0 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 4] []) (.reg (.xmm 0))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 66) (ForAllInputs (DataLoadPre (π.pc code 66) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0x8)) s ((π.pc code 66) + BitVec.ofNat 64 6)) 8)) (movsdXmmM64Effect (π.pc code 66) 6 0 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 67) (testR32R32Effect (π.pc code 67) 2 5 5) (EffectPart.reads (.flag .SF) [.gpr 5, .gpr 5] []) (.flag .SF)) #v[5, 5]
    (.letOp (n := 58) (.exec (π.pc code 67) (fun s => s.RIP = (π.pc code 67)) (testR32R32Effect (π.pc code 67) 2 5 5) (Reg.operands [.gpr 5, .gpr 5] [])) #v[5, 5]
    (.letOp (n := 59) (.pure (condOp 9)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (movR32R32Effect (π.pc code 51) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (movR32R32Effect (π.pc code 51) 2 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 52) (pxorXmmXmmEffect (π.pc code 52) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 58) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (pxorXmmXmmEffect (π.pc code 52) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 59) (.out (π.pc code 53) (leaR64Effect (π.pc code 53) 6 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 4] []) (.reg (.gpr 6))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (leaR64Effect (π.pc code 53) 6 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 54) (movR64R64Effect (π.pc code 54) 7 4) (EffectPart.reads (.reg (.gpr 7)) [.gpr 4] []) (.reg (.gpr 7))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 54) (fun s => s.RIP = (π.pc code 54)) (movR64R64Effect (π.pc code 54) 7 4) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.out (π.pc code 55) (shrR32Effect (π.pc code 55) 3 2 23) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 64) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (shrR32Effect (π.pc code 55) 3 2 23) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[55]
    (.letOp (n := 65) (.out (π.pc code 56) (xorR32R32Effect (π.pc code 56) 3 8 8) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (xorR32R32Effect (π.pc code 56) 3 8 8) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 57) (subR32Imm32Effect (π.pc code 57) 6 2 0x96) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (subR32Imm32Effect (π.pc code 57) 6 2 0x96) (Reg.operands [.gpr 2] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 58) (movR32R32Effect (π.pc code 58) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[67]
    (.letOp (n := 70) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (movR32R32Effect (π.pc code 58) 2 1 2) (Reg.operands [.gpr 2] [])) #v[67]
    (.letOp (n := 71) (.out (π.pc code 59) (shlR32Effect (π.pc code 59) 3 1 23) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 1))) #v[69]
    (.letOp (n := 72) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (shlR32Effect (π.pc code 59) 3 1 23) (Reg.operands [.gpr 1, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[69]
    (.letOp (n := 73) (.out (π.pc code 60) (subR32R32Effect (π.pc code 60) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[0, 71]
    (.letOp (n := 74) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (subR32R32Effect (π.pc code 60) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 71]
    (.letOp (n := 75) (.out (π.pc code 61) (movR32Imm32Effect (π.pc code 61) 5 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 76) (.exec (π.pc code 61) (fun s => s.RIP = (π.pc code 61)) (movR32Imm32Effect (π.pc code 61) 5 1 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 77) (.out (π.pc code 62) (movdXmmR32Effect (π.pc code 62) 4 5 0) (EffectPart.reads (.reg (.xmm 5)) [.gpr 0] []) (.reg (.xmm 5))) #v[73]
    (.letOp (n := 78) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (movdXmmR32Effect (π.pc code 62) 4 5 0) (Reg.operands [.gpr 0] [])) #v[73]
    (.letOp (n := 79) (.out (π.pc code 63) (cvtss2sdXmmXmmEffect (π.pc code 63) 4 0 5) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 5, .mxcsr] []) (.reg (.mxcsr))) #v[57, 77, 39]
    (.letOp (n := 80) (.out (π.pc code 63) (cvtss2sdXmmXmmEffect (π.pc code 63) 4 0 5) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 5, .mxcsr] []) (.reg (.xmm 0))) #v[57, 77, 39]
    (.letOp (n := 81) (.exec (π.pc code 63) (FpMasked (fun s => s.RIP = (π.pc code 63))) (cvtss2sdXmmXmmEffect (π.pc code 63) 4 0 5) (Reg.operands [.xmm 0, .xmm 5, .mxcsr] [])) #v[57, 77, 39]
    (.letOp (n := 82) (.exec (π.pc code 64) (ForAllInputs (DataStorePre (π.pc code 64) (fun s => AddrMode.addr (.sib 4 none 0 .none) s ((π.pc code 64) + BitVec.ofNat 64 5)) 8)) (movsdM64XmmEffect (π.pc code 64) 5 0 (.sib 4 none 0 .none)) (Reg.operands [.xmm 0, .gpr 4] [])) #v[80, 4]
    (.letOp (n := 83) (.out (π.pc code 65) (callEffect (fun _ => (π.sym "__rem_pio2_large")) (π.pc code 66)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 84) (.exec (π.pc code 65) (ForAllInputs (DataPushPre (π.pc code 65))) (callEffect (fun _ => (π.sym "__rem_pio2_large")) (π.pc code 66)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 85) (.const ⟨64, π.pc code 66⟩) #v[]
    (.terminate (.call ⟨.fn "__rem_pio2_large", RegMap.args [(0, 73), (1, 75), (2, 67), (3, 3), (4, 83), (5, 5), (6, 59), (7, 61), (8, 65), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 80), (24, 24), (25, 25), (26, 26), (27, 27), (28, 77), (29, 29), (30, 30), (31, 31), (32, 32), (39, 79), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 86⟩ { target := .local 11, kept := #v[], arity := rfl, guard := some (Fin.last 85) }))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (mulsdXmmXmmEffect (π.pc code 45) 4 3 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[26, 24, 39]
    (.letOp (n := 56) (.out (π.pc code 45) (mulsdXmmXmmEffect (π.pc code 45) 4 3 1) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 1, .mxcsr] []) (.reg (.xmm 3))) #v[26, 24, 39]
    (.letOp (n := 57) (.exec (π.pc code 45) (FpMasked (fun s => s.RIP = (π.pc code 45))) (mulsdXmmXmmEffect (π.pc code 45) 4 3 1) (Reg.operands [.xmm 3, .xmm 1, .mxcsr] [])) #v[26, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 46) (mulsdXmmM64Effect (π.pc code 46) 8 1 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 55]
    (.letOp (n := 59) (.out (π.pc code 46) (mulsdXmmM64Effect (π.pc code 46) 8 1 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 55]
    (.letOp (n := 60) (.exec (π.pc code 46) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 46) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 46) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 46) 8 1 (.rip (π.rel32 code 8))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 55]
    (.letOp (n := 61) (.out (π.pc code 47) (subsdXmmXmmEffect (π.pc code 47) 4 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[25, 56, 58]
    (.letOp (n := 62) (.out (π.pc code 47) (subsdXmmXmmEffect (π.pc code 47) 4 2 3) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.xmm 2))) #v[25, 56, 58]
    (.letOp (n := 63) (.exec (π.pc code 47) (FpMasked (fun s => s.RIP = (π.pc code 47))) (subsdXmmXmmEffect (π.pc code 47) 4 2 3) (Reg.operands [.xmm 2, .xmm 3, .mxcsr] [])) #v[25, 56, 58]
    (.letOp (n := 64) (.out (π.pc code 48) (subsdXmmXmmEffect (π.pc code 48) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[62, 59, 61]
    (.letOp (n := 65) (.out (π.pc code 48) (subsdXmmXmmEffect (π.pc code 48) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[62, 59, 61]
    (.letOp (n := 66) (.exec (π.pc code 48) (FpMasked (fun s => s.RIP = (π.pc code 48))) (subsdXmmXmmEffect (π.pc code 48) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[62, 59, 61]
    (.letOp (n := 67) (.out (π.pc code 49) (movapdXmmXmmEffect (π.pc code 49) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 2] []) (.reg (.xmm 0))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movapdXmmXmmEffect (π.pc code 49) 4 0 2) (Reg.operands [.xmm 2] [])) #v[65]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 67), (24, 59), (25, 65), (26, 56), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 64), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (subsdXmmM64Effect (π.pc code 43) 8 1 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 43) (subsdXmmM64Effect (π.pc code 43) 8 1 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 43) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 43) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 43) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (π.pc code 43) 8 1 (.rip (π.rel32 code 7))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.letOp (n := 58) (.out (π.pc code 44) (subR32Imm8Effect (π.pc code 44) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (subR32Imm8Effect (π.pc code 44) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (addsdXmmM64Effect (π.pc code 40) 8 1 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 40) (addsdXmmM64Effect (π.pc code 40) 8 1 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 40) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 40) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 40) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 40) 8 1 (.rip (π.rel32 code 6))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.letOp (n := 58) (.out (π.pc code 41) (addR32Imm8Effect (π.pc code 41) 3 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 59) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (addR32Imm8Effect (π.pc code 41) 3 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (24, 56), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (comisdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 38) (comisdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.flag .CF) [.xmm 0, .mxcsr] []) (.flag .CF)) #v[23, 39]
    (.letOp (n := 57) (.out (π.pc code 38) (comisdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.flag .ZF) [.xmm 0, .mxcsr] []) (.flag .ZF)) #v[23, 39]
    (.letOp (n := 58) (.exec (π.pc code 38) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 38) + BitVec.ofNat 64 8)) 8))) (comisdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 5))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.letOp (n := 59) (.pure (condOp 6)) #v[56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (cvttsd2siR32XmmEffect (π.pc code 29) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 29) (cvttsd2siR32XmmEffect (π.pc code 29) 4 0 1) (EffectPart.reads (.reg (.gpr 0)) [.xmm 1, .mxcsr] []) (.reg (.gpr 0))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 29) (FpMasked (fun s => s.RIP = (π.pc code 29))) (cvttsd2siR32XmmEffect (π.pc code 29) 4 0 1) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.letOp (n := 58) (.out (π.pc code 30) (mulsdXmmXmmEffect (π.pc code 30) 4 4 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[27, 26, 55]
    (.letOp (n := 59) (.out (π.pc code 30) (mulsdXmmXmmEffect (π.pc code 30) 4 4 3) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 3, .mxcsr] []) (.reg (.xmm 4))) #v[27, 26, 55]
    (.letOp (n := 60) (.exec (π.pc code 30) (FpMasked (fun s => s.RIP = (π.pc code 30))) (mulsdXmmXmmEffect (π.pc code 30) 4 4 3) (Reg.operands [.xmm 4, .xmm 3, .mxcsr] [])) #v[27, 26, 55]
    (.letOp (n := 61) (.out (π.pc code 31) (subsdXmmXmmEffect (π.pc code 31) 4 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[23, 59, 58]
    (.letOp (n := 62) (.out (π.pc code 31) (subsdXmmXmmEffect (π.pc code 31) 4 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[23, 59, 58]
    (.letOp (n := 63) (.exec (π.pc code 31) (FpMasked (fun s => s.RIP = (π.pc code 31))) (subsdXmmXmmEffect (π.pc code 31) 4 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[23, 59, 58]
    (.letOp (n := 64) (.out (π.pc code 32) (movsdXmmM64Effect (π.pc code 32) 8 4 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 4)) [] []) (.reg (.xmm 4))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 32) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 32) 8 4 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.out (π.pc code 33) (mulsdXmmXmmEffect (π.pc code 33) 4 4 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[64, 24, 61]
    (.letOp (n := 67) (.out (π.pc code 33) (mulsdXmmXmmEffect (π.pc code 33) 4 4 1) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 1, .mxcsr] []) (.reg (.xmm 4))) #v[64, 24, 61]
    (.letOp (n := 68) (.exec (π.pc code 33) (FpMasked (fun s => s.RIP = (π.pc code 33))) (mulsdXmmXmmEffect (π.pc code 33) 4 4 1) (Reg.operands [.xmm 4, .xmm 1, .mxcsr] [])) #v[64, 24, 61]
    (.letOp (n := 69) (.out (π.pc code 34) (subsdXmmXmmEffect (π.pc code 34) 4 0 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[62, 67, 66]
    (.letOp (n := 70) (.out (π.pc code 34) (subsdXmmXmmEffect (π.pc code 34) 4 0 4) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 4, .mxcsr] []) (.reg (.xmm 0))) #v[62, 67, 66]
    (.letOp (n := 71) (.exec (π.pc code 34) (FpMasked (fun s => s.RIP = (π.pc code 34))) (subsdXmmXmmEffect (π.pc code 34) 4 0 4) (Reg.operands [.xmm 0, .xmm 4, .mxcsr] [])) #v[62, 67, 66]
    (.letOp (n := 72) (.out (π.pc code 35) (movsdXmmM64Effect (π.pc code 35) 8 4 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 4)) [] []) (.reg (.xmm 4))) #v[]
    (.letOp (n := 73) (.exec (π.pc code 35) (ForAllInputs (DataLoadPre (π.pc code 35) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 35) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 35) 8 4 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 74) (.out (π.pc code 36) (comisdXmmXmmEffect (π.pc code 36) 4 4 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[72, 70, 69]
    (.letOp (n := 75) (.out (π.pc code 36) (comisdXmmXmmEffect (π.pc code 36) 4 4 0) (EffectPart.reads (.flag .CF) [.xmm 4, .xmm 0, .mxcsr] []) (.flag .CF)) #v[72, 70, 69]
    (.letOp (n := 76) (.out (π.pc code 36) (comisdXmmXmmEffect (π.pc code 36) 4 4 0) (EffectPart.reads (.flag .ZF) [.xmm 4, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[72, 70, 69]
    (.letOp (n := 77) (.exec (π.pc code 36) (FpMasked (fun s => s.RIP = (π.pc code 36))) (comisdXmmXmmEffect (π.pc code 36) 4 4 0) (Reg.operands [.xmm 4, .xmm 0, .mxcsr] [])) #v[72, 70, 69]
    (.letOp (n := 78) (.pure (condOp 7)) #v[75, 76]
    (.terminate (.condBr (Fin.last 78) ⟨.local 8, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (19, 76), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩ ⟨.local 6, RegMap.args [(0, 56), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 75), (19, 76), (22, 22), (23, 70), (24, 24), (25, 25), (26, 26), (27, 72), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 74), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movsdXmmM64Effect (π.pc code 19) 8 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 19) (ForAllInputs (DataLoadPre (π.pc code 19) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 19) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 19) 8 1 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 20) (pxorXmmXmmEffect (π.pc code 20) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (pxorXmmXmmEffect (π.pc code 20) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 59) (.out (π.pc code 21) (movsdXmmM64Effect (π.pc code 21) 8 3 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 3)) [] []) (.reg (.xmm 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 21) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 21) 8 3 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 22) (cvtss2sdXmmXmmEffect (π.pc code 22) 4 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[57, 23, 39]
    (.letOp (n := 62) (.out (π.pc code 22) (cvtss2sdXmmXmmEffect (π.pc code 22) 4 2 0) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.xmm 2))) #v[57, 23, 39]
    (.letOp (n := 63) (.exec (π.pc code 22) (FpMasked (fun s => s.RIP = (π.pc code 22))) (cvtss2sdXmmXmmEffect (π.pc code 22) 4 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[57, 23, 39]
    (.letOp (n := 64) (.out (π.pc code 23) (movsdXmmM64Effect (π.pc code 23) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 65) (.exec (π.pc code 23) (ForAllInputs (DataLoadPre (π.pc code 23) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 23) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 23) 8 0 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.out (π.pc code 24) (mulsdXmmXmmEffect (π.pc code 24) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 62, 61]
    (.letOp (n := 67) (.out (π.pc code 24) (mulsdXmmXmmEffect (π.pc code 24) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[55, 62, 61]
    (.letOp (n := 68) (.exec (π.pc code 24) (FpMasked (fun s => s.RIP = (π.pc code 24))) (mulsdXmmXmmEffect (π.pc code 24) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[55, 62, 61]
    (.letOp (n := 69) (.out (π.pc code 25) (addsdXmmXmmEffect (π.pc code 25) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[67, 64, 66]
    (.letOp (n := 70) (.out (π.pc code 25) (addsdXmmXmmEffect (π.pc code 25) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[67, 64, 66]
    (.letOp (n := 71) (.exec (π.pc code 25) (FpMasked (fun s => s.RIP = (π.pc code 25))) (addsdXmmXmmEffect (π.pc code 25) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[67, 64, 66]
    (.letOp (n := 72) (.out (π.pc code 26) (subsdXmmXmmEffect (π.pc code 26) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[70, 64, 69]
    (.letOp (n := 73) (.out (π.pc code 26) (subsdXmmXmmEffect (π.pc code 26) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[70, 64, 69]
    (.letOp (n := 74) (.exec (π.pc code 26) (FpMasked (fun s => s.RIP = (π.pc code 26))) (subsdXmmXmmEffect (π.pc code 26) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[70, 64, 69]
    (.letOp (n := 75) (.out (π.pc code 27) (movapdXmmXmmEffect (π.pc code 27) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 2] []) (.reg (.xmm 0))) #v[62]
    (.letOp (n := 76) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movapdXmmXmmEffect (π.pc code 27) 4 0 2) (Reg.operands [.xmm 2] [])) #v[62]
    (.letOp (n := 77) (.out (π.pc code 28) (movapdXmmXmmEffect (π.pc code 28) 4 4 1) (EffectPart.reads (.reg (.xmm 4)) [.xmm 1] []) (.reg (.xmm 4))) #v[73]
    (.letOp (n := 78) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movapdXmmXmmEffect (π.pc code 28) 4 4 1) (Reg.operands [.xmm 1] [])) #v[73]
    (.terminate (.br ⟨.local 5, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 75), (24, 73), (25, 62), (26, 59), (27, 77), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 72), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 79⟩)))))))))))))))))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 14) (ForAllInputs (DataStorePre (π.pc code 14) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 14) + BitVec.ofNat 64 4)) 8)) (movsdM64XmmEffect (π.pc code 14) 4 0 (.base 3 .none)) (Reg.operands [.xmm 0, .gpr 3] [])) #v[23, 3]
    (.letOp (n := 56) (.out (π.pc code 15) (addR64Imm8Effect (π.pc code 15) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (addR64Imm8Effect (π.pc code 15) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[56]
    (.letOp (n := 59) (.out (π.pc code 16) (popR64Effect (π.pc code 16) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 16) (ForAllInputs (DataPopPre (π.pc code 16))) (popR64Effect (π.pc code 16) 1 3) (Reg.operands [.gpr 4] [])) #v[56]
    (.letOp (n := 61) (.out (π.pc code 17) (popR64Effect (π.pc code 17) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[59]
    (.letOp (n := 62) (.out (π.pc code 17) (popR64Effect (π.pc code 17) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 63) (.exec (π.pc code 17) (ForAllInputs (DataPopPre (π.pc code 17))) (popR64Effect (π.pc code 17) 1 5) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 64) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[62]
    (.letOp (n := 65) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 18) (ForAllInputs (DataRetPre (π.pc code 18))) (retEffect) (Reg.operands [.gpr 4] [])) #v[62]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 58), (4, 65), (5, 61), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67) (some ⟨64, by decide⟩))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (subssXmmXmmEffect (π.pc code 11) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 11) (subssXmmXmmEffect (π.pc code 11) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 11) (FpMasked (fun s => s.RIP = (π.pc code 11))) (subssXmmXmmEffect (π.pc code 11) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 12) (xorR32R32Effect (π.pc code 12) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (xorR32R32Effect (π.pc code 12) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 13) (cvtss2sdXmmXmmEffect (π.pc code 13) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[56, 56, 55]
    (.letOp (n := 61) (.out (π.pc code 13) (cvtss2sdXmmXmmEffect (π.pc code 13) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[56, 56, 55]
    (.letOp (n := 62) (.exec (π.pc code 13) (FpMasked (fun s => s.RIP = (π.pc code 13))) (cvtss2sdXmmXmmEffect (π.pc code 13) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[56, 56, 55]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 61), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (cmpEaxImm32Effect (π.pc code 9) 0x7f7fffff) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 9) (cmpEaxImm32Effect (π.pc code 9) 0x7f7fffff) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpEaxImm32Effect (π.pc code 9) 0x7f7fffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[4, 5]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[4, 5]
    (.letOp (n := 57) (.out (π.pc code 1) (movdR32XmmEffect (π.pc code 1) 4 5 0) (EffectPart.reads (.reg (.gpr 5)) [.xmm 0] []) (.reg (.gpr 5))) #v[23]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movdR32XmmEffect (π.pc code 1) 4 5 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[55, 3]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 61) (.out (π.pc code 3) (movR32R32Effect (π.pc code 3) 2 0 5) (EffectPart.reads (.reg (.gpr 0)) [.gpr 5] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR32R32Effect (π.pc code 3) 2 0 5) (Reg.operands [.gpr 5] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 5) (andEaxImm32Effect (π.pc code 5) 0x7fffffff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (andEaxImm32Effect (π.pc code 5) 0x7fffffff) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 6) (subR64Imm8Effect (π.pc code 6) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[59]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64Imm8Effect (π.pc code 6) 4 0x18) (Reg.operands [.gpr 4] [])) #v[59]
    (.letOp (n := 69) (.out (π.pc code 7) (cmpEaxImm32Effect (π.pc code 7) 0x4dc90fda) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[65]
    (.letOp (n := 70) (.out (π.pc code 7) (cmpEaxImm32Effect (π.pc code 7) 0x4dc90fda) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[65]
    (.letOp (n := 71) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (cmpEaxImm32Effect (π.pc code 7) 0x4dc90fda) (Reg.operands [.gpr 0] [])) #v[65]
    (.letOp (n := 72) (.pure (condOp 6)) #v[69, 70]
    (.terminate (.condBr (Fin.last 72) ⟨.local 4, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩ ⟨.local 1, RegMap.args [(0, 65), (1, 1), (2, 2), (3, 63), (4, 67), (5, 57), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 69), (19, 70), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 73⟩)))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node
    (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__rem_pio2f", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40e819 : Nat := 0
noncomputable abbrev block_0x40e834 : Nat := 1
noncomputable abbrev block_0x40e83f : Nat := 2
noncomputable abbrev block_0x40e849 : Nat := 3
noncomputable abbrev block_0x40e854 : Nat := 4
noncomputable abbrev block_0x40e888 : Nat := 5
noncomputable abbrev block_0x40e8b2 : Nat := 6
noncomputable abbrev block_0x40e8bc : Nat := 7
noncomputable abbrev block_0x40e8c9 : Nat := 8
noncomputable abbrev block_0x40e8d4 : Nat := 9
noncomputable abbrev block_0x40e8f1 : Nat := 10
noncomputable abbrev block_0x40e929 : Nat := 11
noncomputable abbrev block_0x40e937 : Nat := 12

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 13 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 13 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__rem_pio2f
