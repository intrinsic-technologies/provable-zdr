/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Imul
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movdqa
import X86Proofs.Lift.Generated.Footprints.Movdqu
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Mul
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Por
import X86Proofs.Lift.Generated.Footprints.Psrldq
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.calloc

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x41, 0x54, 0x49, 0x89, 0xF4, 0x55, 0x53, 0x48, 0x85, 0xF6, 0x74, 0x08, 0x48, 0x89, 0xF0, 0x48,
    0xF7, 0xE7, 0x70, 0x3F, 0x4C, 0x0F, 0xAF, 0xE7, 0x4C, 0x89, 0xE7, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x89, 0xC3, 0x48, 0x85, 0xC0, 0x74, 0x36, 0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0,
    0x74, 0x36, 0x49, 0x81, 0xFC, 0xFF, 0x0F, 0x00, 0x00, 0x0F, 0x86, 0x97, 0x00, 0x00, 0x00, 0x4A,
    0x8D, 0x3C, 0x23, 0xBD, 0x00, 0x10, 0x00, 0x00, 0x48, 0x89, 0xFA, 0x81, 0xE2, 0xFF, 0x0F, 0x00,
    0x00, 0xEB, 0x5E, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xC7, 0x00, 0x0C, 0x00, 0x00, 0x00, 0x31, 0xDB,
    0x48, 0x89, 0xD8, 0x5B, 0x5D, 0x41, 0x5C, 0xC3, 0x48, 0x89, 0xDF, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x85, 0xC0, 0x74, 0xBE, 0xEB, 0xEA, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xEA, 0x10, 0x48, 0x39, 0xFA, 0x74, 0x1F, 0xF3, 0x0F, 0x6F, 0x42, 0xF0, 0x66, 0x0F,
    0x6F, 0xC8, 0x66, 0x0F, 0x73, 0xD9, 0x08, 0x66, 0x0F, 0xEB, 0xC1, 0x66, 0x48, 0x0F, 0x7E, 0xC1,
    0x48, 0x85, 0xC9, 0x74, 0xDB, 0x48, 0x89, 0xD7, 0x48, 0x89, 0xE9, 0x48, 0x29, 0xC1, 0x48, 0x01,
    0xCA, 0x48, 0x29, 0xD7, 0x31, 0xF6, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0xC4, 0x49, 0x29,
    0xDC, 0x49, 0x81, 0xFC, 0xFF, 0x0F, 0x00, 0x00, 0x76, 0x0C, 0x48, 0x8D, 0xB8, 0x00, 0xF0, 0xFF,
    0xFF, 0x48, 0x89, 0xC2, 0xEB, 0xAE, 0x4C, 0x89, 0xE2, 0x48, 0x89, 0xDF, 0x31, 0xF6, 0x5B, 0x5D,
    0x41, 0x5C, 0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 2), (0x2, 3), (0x5, 1), (0x6, 1), (0x7, 3), (0xa, 2), (0xc, 3), (0xf, 3),
    (0x12, 2), (0x14, 4), (0x18, 3), (0x1b, 5), (0x20, 3), (0x23, 3), (0x26, 2), (0x28, 6),
    (0x2e, 2), (0x30, 2), (0x32, 7), (0x39, 6), (0x3f, 4), (0x43, 5), (0x48, 3), (0x4b, 6),
    (0x51, 2), (0x53, 5), (0x58, 6), (0x5e, 2), (0x60, 3), (0x63, 1), (0x64, 1), (0x65, 2),
    (0x67, 1), (0x68, 3), (0x6b, 5), (0x70, 2), (0x72, 2), (0x74, 2), (0x80, 4), (0x84, 3),
    (0x87, 2), (0x89, 5), (0x8e, 4), (0x92, 5), (0x97, 4), (0x9b, 5), (0xa0, 3), (0xa3, 2),
    (0xa5, 3), (0xa8, 3), (0xab, 3), (0xae, 3), (0xb1, 3), (0xb4, 2), (0xb6, 5), (0xbb, 3),
    (0xbe, 3), (0xc1, 7), (0xc8, 2), (0xca, 7), (0xd1, 3), (0xd4, 2), (0xd6, 3), (0xd9, 3),
    (0xdc, 2), (0xde, 1), (0xdf, 1), (0xe0, 2), (0xe2, 5)]
  relocs := [⟨0x1c, .plt32, "malloc", (-4)⟩, ⟨0x2a, .pc32, "__malloc_replaced", (-4)⟩,
    ⟨0x54, .plt32, "__errno_location", (-4)⟩, ⟨0x6c, .plt32, "__malloc_allzerop", (-4)⟩,
    ⟨0xb7, .plt32, "memset", (-4)⟩, ⟨0xe3, .plt32, "memset", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0xf (.node 0x28 (.node 0x65
    (.node 0xd9 .nil .nil) .nil) (.node 0xa3 .nil .nil)) (.node 0x4b (.node 0x84 .nil .nil)
    (.node 0xbb .nil .nil))) (.node 0x1b (.node 0x39 (.node 0x70 (.node 0xe0 .nil .nil) .nil)
    (.node 0xae .nil .nil)) (.node 0x5e (.node 0x92 .nil .nil) (.node 0xca .nil .nil))))
    (.node 0xa (.node 0x14 (.node 0x30 (.node 0x68 (.node 0xde .nil .nil) .nil)
    (.node 0xa8 .nil .nil)) (.node 0x53 (.node 0x89 .nil .nil) (.node 0xc1 .nil .nil)))
    (.node 0x23 (.node 0x43 (.node 0x74 .nil .nil) (.node 0xb4 .nil .nil)) (.node 0x63
    (.node 0x9b .nil .nil) (.node 0xd4 .nil .nil))))) (.node 0x5 (.node 0x7 (.node 0x12
    (.node 0x2e (.node 0x67 (.node 0xdc .nil .nil) .nil) (.node 0xa5 .nil .nil)) (.node 0x51
    (.node 0x87 .nil .nil) (.node 0xbe .nil .nil))) (.node 0x20 (.node 0x3f (.node 0x72
    (.node 0xe2 .nil .nil) .nil) (.node 0xb1 .nil .nil)) (.node 0x60 (.node 0x97 .nil .nil)
    (.node 0xd1 .nil .nil)))) (.node 0xc (.node 0x18 (.node 0x32 (.node 0x6b
    (.node 0xdf .nil .nil) .nil) (.node 0xab .nil .nil)) (.node 0x58 (.node 0x8e .nil .nil)
    (.node 0xc8 .nil .nil))) (.node 0x26 (.node 0x48 (.node 0x80 .nil .nil)
    (.node 0xb6 .nil .nil)) (.node 0x64 (.node 0xa0 .nil .nil) (.node 0xd6 .nil .nil))))))
  firsts := (.node 0x0 (.node 0x6 (.node 0xc (.node 0x19 (.node 0x27 .nil .nil) .nil) (.node 0x21
    (.node 0x34 .nil .nil) .nil)) (.node 0x12 (.node 0x1b (.node 0x30 .nil .nil) .nil) (.node 0x25
    (.node 0x3b .nil .nil) .nil))) (.node 0x9 (.node 0xf (.node 0x1a (.node 0x29 .nil .nil) .nil)
    (.node 0x23 (.node 0x37 .nil .nil) .nil)) (.node 0x14 (.node 0x1c (.node 0x31 .nil .nil) .nil)
    (.node 0x26 (.node 0x3e .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 1] (.node [2, 4, 1] (.node [2, 2, 1] (.node [3]
    (.node [2, 1] .nil .nil) .nil) (.node [2, 3] (.node [2, 2, 3] .nil .nil) .nil)) (.node [3, 1]
    (.node [2] (.node [2] .nil .nil) .nil) (.node [0] (.node [2, 2, 0] .nil .nil) .nil)))
    (.node [2, 2, 3] (.node [2, 2, 1] (.node [1] (.node [2, 2, 2, 2, 2, 2, 1] .nil .nil) .nil)
    (.node [2, 1] (.node [2, 2, 3, 1] .nil .nil) .nil)) (.node [2, 2, 2, 2, 0]
    (.node [2, 3, 3, 3, 3] (.node [2, 2, 2] .nil .nil) .nil) (.node [2]
    (.node [2, 2, 2, 3, 3, 3, 0] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0fff7 (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffbd .nil .nil) .nil) (.node 0x6dff81ffc0ff7f
    (.node 0x6dff81ffc0ffbf .nil .nil) .nil)) (.node 0x6dff81ffc0ff1b (.node 0x6dff81ffc0efd6
    (.node 0x6dff81ffc0ff3d .nil .nil) .nil) (.node 0x6dff81ffc0efde
    (.node 0x6dff81ffc0ff39 .nil .nil) .nil))) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ff7e
    (.node 0x6dff81ffc0efd7 (.node 0x6dff81fe40ffbd .nil .nil) .nil) (.node 0x6dff81ffc0ffdf
    (.node 0x6dff81ffc0ef3b .nil .nil) .nil)) (.node 0x6dff81ffc0ff1b (.node 0x6dff81ffc0efde
    (.node 0x6dff81ffc0ffbd .nil .nil) .nil) (.node 0x6dff81ffc0ffbd
    (.node 0x6dff81ffc0ff1b .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 62) (movR64R64Effect (π.pc code 62) 2 12) (EffectPart.reads (.reg (.gpr 2)) [.gpr 12] []) (.reg (.gpr 2))) #v[12]
    (.letOp (n := 56) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (movR64R64Effect (π.pc code 62) 2 12) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 57) (.out (π.pc code 63) (movR64R64Effect (π.pc code 63) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 58) (.exec (π.pc code 63) (fun s => s.RIP = (π.pc code 63)) (movR64R64Effect (π.pc code 63) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 59) (.out (π.pc code 64) (xorR32R32Effect (π.pc code 64) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 64) (fun s => s.RIP = (π.pc code 64)) (xorR32R32Effect (π.pc code 64) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 65) (popR64Effect (π.pc code 65) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 62) (.out (π.pc code 65) (popR64Effect (π.pc code 65) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 65) (ForAllInputs (DataPopPre (π.pc code 65))) (popR64Effect (π.pc code 65) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 64) (.out (π.pc code 66) (popR64Effect (π.pc code 66) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[62]
    (.letOp (n := 65) (.out (π.pc code 66) (popR64Effect (π.pc code 66) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[62]
    (.letOp (n := 66) (.exec (π.pc code 66) (ForAllInputs (DataPopPre (π.pc code 66))) (popR64Effect (π.pc code 66) 1 5) (Reg.operands [.gpr 4] [])) #v[62]
    (.letOp (n := 67) (.out (π.pc code 67) (popR64Effect (π.pc code 67) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[65]
    (.letOp (n := 68) (.out (π.pc code 67) (popR64Effect (π.pc code 67) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[65]
    (.letOp (n := 69) (.exec (π.pc code 67) (ForAllInputs (DataPopPre (π.pc code 67))) (popR64Effect (π.pc code 67) 2 12) (Reg.operands [.gpr 4] [])) #v[65]
    (.terminate (.br ⟨.fn "memset", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 61), (4, 68), (5, 64), (6, 59), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 67), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (leaR64Effect (π.pc code 59) 7 (.base 0 (.d32 0xfffff000))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (leaR64Effect (π.pc code 59) 7 (.base 0 (.d32 0xfffff000))) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 60) (movR64R64Effect (π.pc code 60) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 60) (fun s => s.RIP = (π.pc code 60)) (movR64R64Effect (π.pc code 60) 2 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 0), (2, 57), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (movR64R64Effect (π.pc code 55) 12 0) (EffectPart.reads (.reg (.gpr 12)) [.gpr 0] []) (.reg (.gpr 12))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (movR64R64Effect (π.pc code 55) 12 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 56) (subR64R64Effect (π.pc code 56) 12 3) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 3] []) (.reg (.gpr 12))) #v[55, 3]
    (.letOp (n := 58) (.exec (π.pc code 56) (fun s => s.RIP = (π.pc code 56)) (subR64R64Effect (π.pc code 56) 12 3) (Reg.operands [.gpr 12, .gpr 3] [])) #v[55, 3]
    (.letOp (n := 59) (.out (π.pc code 57) (cmpR64Imm32Effect (π.pc code 57) 12 0xfff) (EffectPart.reads (.flag .CF) [.gpr 12] []) (.flag .CF)) #v[57]
    (.letOp (n := 60) (.out (π.pc code 57) (cmpR64Imm32Effect (π.pc code 57) 12 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[57]
    (.letOp (n := 61) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (cmpR64Imm32Effect (π.pc code 57) 12 0xfff) (Reg.operands [.gpr 12] [])) #v[57]
    (.letOp (n := 62) (.pure (condOp 6)) #v[59, 60]
    (.terminate (.condBr (Fin.last 62) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (16, 59), (19, 60), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 52) (subR64R64Effect (π.pc code 52) 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 2] []) (.reg (.gpr 7))) #v[7, 2]
    (.letOp (n := 56) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (subR64R64Effect (π.pc code 52) 7 2) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 2]
    (.letOp (n := 57) (.out (π.pc code 53) (xorR32R32Effect (π.pc code 53) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 53) (fun s => s.RIP = (π.pc code 53)) (xorR32R32Effect (π.pc code 53) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 54) (callEffect (fun _ => (π.sym "memset")) (π.pc code 55)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 54) (ForAllInputs (DataPushPre (π.pc code 54))) (callEffect (fun _ => (π.sym "memset")) (π.pc code 55)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 55⟩) #v[]
    (.terminate (.call ⟨.fn "memset", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 20, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (movR64R64Effect (π.pc code 49) 1 5) (EffectPart.reads (.reg (.gpr 1)) [.gpr 5] []) (.reg (.gpr 1))) #v[5]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (movR64R64Effect (π.pc code 49) 1 5) (Reg.operands [.gpr 5] [])) #v[5]
    (.letOp (n := 57) (.out (π.pc code 50) (subR64R64Effect (π.pc code 50) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 50) (fun s => s.RIP = (π.pc code 50)) (subR64R64Effect (π.pc code 50) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 51) (addR64R64Effect (π.pc code 51) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[2, 57]
    (.letOp (n := 60) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (addR64R64Effect (π.pc code 51) 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[2, 57]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 57), (2, 59), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (movR64R64Effect (π.pc code 48) 7 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 2] []) (.reg (.gpr 7))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (movR64R64Effect (π.pc code 48) 7 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (movdquXmmM128Effect (π.pc code 41) 5 0 (.base 2 (.d8 0xf0))) (EffectPart.reads (.reg (.xmm 0)) [.gpr 2] []) (.reg (.xmm 0))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 41) (ForAllInputs (DataLoadPre (π.pc code 41) (fun s => AddrMode.addr (.base 2 (.d8 0xf0)) s ((π.pc code 41) + BitVec.ofNat 64 5)) 16)) (movdquXmmM128Effect (π.pc code 41) 5 0 (.base 2 (.d8 0xf0))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 42) (movdqaXmmXmmEffect (π.pc code 42) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movdqaXmmXmmEffect (π.pc code 42) 4 1 0) (Reg.operands [.xmm 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 43) (psrldqXmmImm8Effect (π.pc code 43) 5 1 0x8) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (psrldqXmmImm8Effect (π.pc code 43) 5 1 0x8) (Reg.operands [.xmm 1] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 44) (porXmmXmmEffect (π.pc code 44) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1] []) (.reg (.xmm 0))) #v[55, 59]
    (.letOp (n := 62) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (porXmmXmmEffect (π.pc code 44) 4 0 1) (Reg.operands [.xmm 0, .xmm 1] [])) #v[55, 59]
    (.letOp (n := 63) (.out (π.pc code 45) (movqR64XmmEffect (π.pc code 45) 5 1 0) (EffectPart.reads (.reg (.gpr 1)) [.xmm 0] []) (.reg (.gpr 1))) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movqR64XmmEffect (π.pc code 45) 5 1 0) (Reg.operands [.xmm 0] [])) #v[61]
    (.letOp (n := 65) (.out (π.pc code 46) (testR64R64Effect (π.pc code 46) 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[63, 63]
    (.letOp (n := 66) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (testR64R64Effect (π.pc code 46) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[63, 63]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 14, RegMap.args [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 61), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 63), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 61), (24, 59), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (cmpR64R64Effect (π.pc code 39) 2 7) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 7] []) (.flag .ZF)) #v[2, 7]
    (.letOp (n := 56) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (cmpR64R64Effect (π.pc code 39) 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[2, 7]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 16, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (subR64Imm8Effect (π.pc code 38) 2 0x10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (subR64Imm8Effect (π.pc code 38) 2 0x10) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 0), (2, 55), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b13 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 10, RegMap.args (entryMap (live 13)) 55⟩)

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (testR32R32Effect (π.pc code 35) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (testR32R32Effect (π.pc code 35) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 7 3) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3] []) (.reg (.gpr 7))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 7 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 34) (callEffect (fun _ => (π.sym "__malloc_allzerop")) (π.pc code 35)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 34) (ForAllInputs (DataPushPre (π.pc code 34))) (callEffect (fun _ => (π.sym "__malloc_allzerop")) (π.pc code 35)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 35⟩) #v[]
    (.terminate (.call ⟨.fn "__malloc_allzerop", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 12, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR64R64Effect (π.pc code 28) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (movR64R64Effect (π.pc code 28) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.out (π.pc code 29) (popR64Effect (π.pc code 29) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 29) (ForAllInputs (DataPopPre (π.pc code 29))) (popR64Effect (π.pc code 29) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 1 5) (EffectPart.reads (.reg (.gpr 5)) [.gpr 4] []) (.reg (.gpr 5))) #v[58]
    (.letOp (n := 61) (.out (π.pc code 30) (popR64Effect (π.pc code 30) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 30) (ForAllInputs (DataPopPre (π.pc code 30))) (popR64Effect (π.pc code 30) 1 5) (Reg.operands [.gpr 4] [])) #v[58]
    (.letOp (n := 63) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 2 12) (EffectPart.reads (.reg (.gpr 12)) [.gpr 4] []) (.reg (.gpr 12))) #v[61]
    (.letOp (n := 64) (.out (π.pc code 31) (popR64Effect (π.pc code 31) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[61]
    (.letOp (n := 65) (.exec (π.pc code 31) (ForAllInputs (DataPopPre (π.pc code 31))) (popR64Effect (π.pc code 31) 2 12) (Reg.operands [.gpr 4] [])) #v[61]
    (.letOp (n := 66) (.out (π.pc code 32) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[64]
    (.letOp (n := 67) (.out (π.pc code 32) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[64]
    (.letOp (n := 68) (.exec (π.pc code 32) (ForAllInputs (DataRetPre (π.pc code 32))) (retEffect) (Reg.operands [.gpr 4] [])) #v[64]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 67), (5, 60), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 63), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69) (some ⟨66, by decide⟩))))))))))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (xorR32R32Effect (π.pc code 27) 2 3 3) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (xorR32R32Effect (π.pc code 27) 2 3 3) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 10, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 26) (ForAllInputs (DataStorePre (π.pc code 26) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 26) + BitVec.ofNat 64 6)) 4)) (movM32Imm32Effect (π.pc code 26) 6 (.base 0 .none) 0xc) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 26)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 25) (ForAllInputs (DataPushPre (π.pc code 25))) (callEffect (fun _ => (π.sym "__errno_location")) (π.pc code 26)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 26⟩) #v[]
    (.terminate (.call ⟨.fn "__errno_location", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 8, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (leaR64Effect (π.pc code 20) 7 (.sib 3 (some 12) 0 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 3, .gpr 12] []) (.reg (.gpr 7))) #v[3, 12]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR64Effect (π.pc code 20) 7 (.sib 3 (some 12) 0 .none)) (Reg.operands [.gpr 3, .gpr 12] [])) #v[3, 12]
    (.letOp (n := 57) (.out (π.pc code 21) (movR32Imm32Effect (π.pc code 21) 5 5 0x1000) (EffectPart.reads (.reg (.gpr 5)) [] []) (.reg (.gpr 5))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32Imm32Effect (π.pc code 21) 5 5 0x1000) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 22) (movR64R64Effect (π.pc code 22) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64R64Effect (π.pc code 22) 2 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 23) (andR32Imm32Effect (π.pc code 23) 6 2 0xfff) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (andR32Imm32Effect (π.pc code 23) 6 2 0xfff) (Reg.operands [.gpr 2] [])) #v[59]
    (.terminate (.br ⟨.local 19, RegMap.args [(0, 0), (1, 1), (2, 61), (3, 3), (4, 4), (5, 57), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 18) (cmpR64Imm32Effect (π.pc code 18) 12 0xfff) (EffectPart.reads (.flag .CF) [.gpr 12] []) (.flag .CF)) #v[12]
    (.letOp (n := 56) (.out (π.pc code 18) (cmpR64Imm32Effect (π.pc code 18) 12 0xfff) (EffectPart.reads (.flag .ZF) [.gpr 12] []) (.flag .ZF)) #v[12]
    (.letOp (n := 57) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (cmpR64Imm32Effect (π.pc code 18) 12 0xfff) (Reg.operands [.gpr 12] [])) #v[12]
    (.letOp (n := 58) (.pure (condOp 6)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 22, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR32M32LowEffect (π.pc code 15) 0 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 15) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 15) 0 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 16) (testR32R32Effect (π.pc code 16) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (testR32R32Effect (π.pc code 16) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 11, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64R64Effect (π.pc code 12) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 0] []) (.reg (.gpr 3))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movR64R64Effect (π.pc code 12) 3 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 13) (testR64R64Effect (π.pc code 13) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (testR64R64Effect (π.pc code 13) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (imulR64R64Effect (π.pc code 9) 4 12 7) (EffectPart.reads (.reg (.gpr 12)) [.gpr 12, .gpr 7] []) (.reg (.gpr 12))) #v[12, 7]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (imulR64R64Effect (π.pc code 9) 4 12 7) (Reg.operands [.gpr 12, .gpr 7] [])) #v[12, 7]
    (.letOp (n := 57) (.out (π.pc code 10) (movR64R64Effect (π.pc code 10) 7 12) (EffectPart.reads (.reg (.gpr 7)) [.gpr 12] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR64R64Effect (π.pc code 10) 7 12) (Reg.operands [.gpr 12] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 11) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 12)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 11) (ForAllInputs (DataPushPre (π.pc code 11))) (callEffect (fun _ => (π.sym "malloc")) (π.pc code 12)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.const ⟨64, π.pc code 12⟩) #v[]
    (.terminate (.call ⟨.fn "malloc", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 55), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 61) }))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (movR64R64Effect (π.pc code 6) 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 6] []) (.reg (.gpr 0))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR64R64Effect (π.pc code 6) 0 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 7) (mulR64Effect (π.pc code 7) 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7, .gpr 0] []) (.reg (.gpr 0))) #v[7, 55]
    (.letOp (n := 58) (.out (π.pc code 7) (mulR64Effect (π.pc code 7) 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7, .gpr 0] []) (.reg (.gpr 2))) #v[7, 55]
    (.letOp (n := 59) (.out (π.pc code 7) (mulR64Effect (π.pc code 7) 7) (EffectPart.reads (.flag .OF) [.gpr 7, .gpr 0] []) (.flag .OF)) #v[7, 55]
    (.letOp (n := 60) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (mulR64Effect (π.pc code 7) 7) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 55]
    (.letOp (n := 61) (.pure (condOp 0)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 7, RegMap.args [(0, 57), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 2, RegMap.args [(0, 57), (1, 1), (2, 58), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (21, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (pushR64Effect (π.pc code 0) 2 12) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 12] []) (.reg (.gpr 4))) #v[4, 12]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataPushPre (π.pc code 0))) (pushR64Effect (π.pc code 0) 2 12) (Reg.operands [.gpr 4, .gpr 12] [])) #v[4, 12]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 12 6) (EffectPart.reads (.reg (.gpr 12)) [.gpr 6] []) (.reg (.gpr 12))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 12 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (pushR64Effect (π.pc code 2) 1 5) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 5] []) (.reg (.gpr 4))) #v[55, 5]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (pushR64Effect (π.pc code 2) 1 5) (Reg.operands [.gpr 4, .gpr 5] [])) #v[55, 5]
    (.letOp (n := 61) (.out (π.pc code 3) (pushR64Effect (π.pc code 3) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[59, 3]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataPushPre (π.pc code 3))) (pushR64Effect (π.pc code 3) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[59, 3]
    (.letOp (n := 63) (.out (π.pc code 4) (testR64R64Effect (π.pc code 4) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (testR64R64Effect (π.pc code 4) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 57), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) .nil .nil) .nil) (.node (b13 π) (.node (b21 π) .nil .nil) .nil))) (.node (b2 π) (.node
    (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) .nil) (.node (b12 π) (.node
    (b20 π) .nil .nil) .nil)) (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) .nil) (.node
    (b14 π) (.node (b22 π) .nil .nil) .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"calloc", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x406040 : Nat := 0
noncomputable abbrev block_0x40604c : Nat := 1
noncomputable abbrev block_0x406054 : Nat := 2
noncomputable abbrev block_0x406060 : Nat := 3
noncomputable abbrev block_0x406068 : Nat := 4
noncomputable abbrev block_0x406072 : Nat := 5
noncomputable abbrev block_0x40607f : Nat := 6
noncomputable abbrev block_0x406093 : Nat := 7
noncomputable abbrev block_0x406098 : Nat := 8
noncomputable abbrev block_0x40609e : Nat := 9
noncomputable abbrev block_0x4060a0 : Nat := 10
noncomputable abbrev block_0x4060a8 : Nat := 11
noncomputable abbrev block_0x4060b0 : Nat := 12
noncomputable abbrev block_0x4060b4 : Nat := 13
noncomputable abbrev block_0x4060c0 : Nat := 14
noncomputable abbrev block_0x4060c4 : Nat := 15
noncomputable abbrev block_0x4060c9 : Nat := 16
noncomputable abbrev block_0x4060e5 : Nat := 17
noncomputable abbrev block_0x4060e8 : Nat := 18
noncomputable abbrev block_0x4060f1 : Nat := 19
noncomputable abbrev block_0x4060fb : Nat := 20
noncomputable abbrev block_0x40610a : Nat := 21
noncomputable abbrev block_0x406116 : Nat := 22

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 23 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 23 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.calloc
