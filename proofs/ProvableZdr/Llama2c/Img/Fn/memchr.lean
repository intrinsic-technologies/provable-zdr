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
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.memchr

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x89, 0xF9, 0x40, 0x0F, 0xB6, 0xF6, 0xEB, 0x08, 0x48, 0x83, 0xC1, 0x01, 0x48, 0x83, 0xEA,
    0x01, 0xF6, 0xC1, 0x07, 0x74, 0x4D, 0x48, 0x85, 0xD2, 0x0F, 0x84, 0xD6, 0x00, 0x00, 0x00, 0x0F,
    0xB6, 0x01, 0x39, 0xF0, 0x75, 0xE3, 0x0F, 0xB6, 0x01, 0x39, 0xF0, 0x74, 0x3E, 0x48, 0xB8, 0x01,
    0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x4C, 0x63, 0xCE, 0x53, 0x4C, 0x8D, 0x14, 0x11, 0x48,
    0xBB, 0xFF, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0x4C, 0x0F, 0xAF, 0xC8, 0x48, 0x89, 0xD0,
    0x49, 0xBB, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x48, 0x83, 0xE0, 0xF8, 0x48, 0x01,
    0xC8, 0xEB, 0x21, 0x31, 0xC0, 0x48, 0x85, 0xD2, 0x75, 0xBC, 0xC3, 0x48, 0x89, 0xC8, 0xEB, 0x78,
    0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x48, 0x83, 0xC1, 0x08, 0x4C, 0x89, 0xD2, 0x48, 0x29, 0xCA, 0x48, 0x39, 0xC1, 0x74, 0x39, 0x48,
    0x8B, 0x39, 0x4C, 0x31, 0xCF, 0x4C, 0x8D, 0x04, 0x1F, 0x48, 0xF7, 0xD7, 0x4C, 0x21, 0xC7, 0x4C,
    0x85, 0xDF, 0x74, 0xDC, 0x48, 0x89, 0xC8, 0xEB, 0x1F, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x90,
    0x48, 0x83, 0xC0, 0x01, 0x48, 0x83, 0xEA, 0x01, 0x48, 0x85, 0xD2, 0x74, 0x09, 0x0F, 0xB6, 0x08,
    0x39, 0xF1, 0x75, 0xEC, 0x5B, 0xC3, 0x31, 0xC0, 0xEB, 0xFA, 0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00,
    0x48, 0x83, 0xC0, 0x01, 0x48, 0x83, 0xEA, 0x01, 0x48, 0x85, 0xD2, 0x74, 0x08, 0x0F, 0xB6, 0x08,
    0x39, 0xF1, 0x75, 0xEC, 0xC3, 0x31, 0xC0, 0xC3]
  instrs := [(0x0, 3), (0x3, 4), (0x7, 2), (0x9, 4), (0xd, 4), (0x11, 3), (0x14, 2), (0x16, 3),
    (0x19, 6), (0x1f, 3), (0x22, 2), (0x24, 2), (0x26, 3), (0x29, 2), (0x2b, 2), (0x2d, 10),
    (0x37, 3), (0x3a, 1), (0x3b, 4), (0x3f, 10), (0x49, 4), (0x4d, 3), (0x50, 10), (0x5a, 4),
    (0x5e, 3), (0x61, 2), (0x63, 2), (0x65, 3), (0x68, 2), (0x6a, 1), (0x6b, 3), (0x6e, 2),
    (0x80, 4), (0x84, 3), (0x87, 3), (0x8a, 3), (0x8d, 2), (0x8f, 3), (0x92, 3), (0x95, 4),
    (0x99, 3), (0x9c, 3), (0x9f, 3), (0xa2, 2), (0xa4, 3), (0xa7, 2), (0xc0, 4), (0xc4, 4),
    (0xc8, 3), (0xcb, 2), (0xcd, 3), (0xd0, 2), (0xd2, 2), (0xd4, 1), (0xd5, 1), (0xd6, 2),
    (0xd8, 2), (0xe0, 4), (0xe4, 4), (0xe8, 3), (0xeb, 2), (0xed, 3), (0xf0, 2), (0xf2, 2),
    (0xf4, 1), (0xf5, 2), (0xf7, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0x9 (.node 0x16 (.node 0x2d (.node 0x6e
    (.node 0xf2 .nil .nil) .nil) (.node 0xc4 .nil .nil)) (.node 0x5a (.node 0x95 .nil .nil)
    (.node 0xd6 .nil .nil))) (.node 0x24 (.node 0x3f (.node 0x8a .nil .nil)
    (.node 0xd0 .nil .nil)) (.node 0x65 (.node 0xa2 .nil .nil) (.node 0xe8 .nil .nil))))
    (.node 0x11 (.node 0x1f (.node 0x3a (.node 0x84 (.node 0xf5 .nil .nil) .nil)
    (.node 0xcb .nil .nil)) (.node 0x61 (.node 0x9c .nil .nil) (.node 0xe0 .nil .nil)))
    (.node 0x29 (.node 0x4d (.node 0x8f .nil .nil) (.node 0xd4 .nil .nil)) (.node 0x6a
    (.node 0xa7 .nil .nil) (.node 0xed .nil .nil))))) (.node 0x7 (.node 0xd (.node 0x19
    (.node 0x37 (.node 0x80 (.node 0xf4 .nil .nil) .nil) (.node 0xc8 .nil .nil)) (.node 0x5e
    (.node 0x99 .nil .nil) (.node 0xd8 .nil .nil))) (.node 0x26 (.node 0x49 (.node 0x8d .nil .nil)
    (.node 0xd2 .nil .nil)) (.node 0x68 (.node 0xa4 .nil .nil) (.node 0xeb .nil .nil))))
    (.node 0x14 (.node 0x22 (.node 0x3b (.node 0x87 (.node 0xf7 .nil .nil) .nil)
    (.node 0xcd .nil .nil)) (.node 0x63 (.node 0x9f .nil .nil) (.node 0xe4 .nil .nil)))
    (.node 0x2b (.node 0x50 (.node 0x92 .nil .nil) (.node 0xd5 .nil .nil)) (.node 0x6b
    (.node 0xc0 .nil .nil) (.node 0xf0 .nil .nil))))))
  firsts := (.node 0x0 (.node 0x3 (.node 0x7 (.node 0x1a (.node 0x30 .nil .nil)
    (.node 0x41 .nil .nil)) (.node 0x21 (.node 0x39 .nil .nil) .nil)) (.node 0xc (.node 0x1e
    (.node 0x35 .nil .nil) .nil) (.node 0x2c (.node 0x3d .nil .nil) .nil))) (.node 0x5 (.node 0x9
    (.node 0x1d (.node 0x32 .nil .nil) .nil) (.node 0x25 (.node 0x3b .nil .nil) .nil)) (.node 0xf
    (.node 0x20 (.node 0x37 .nil .nil) .nil) (.node 0x2e (.node 0x40 .nil .nil) .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 0] (.node [2, 2] (.node [2, 1] (.node [2, 2, 1] (.node [2, 1] .nil .nil)
    (.node [2, 3] .nil .nil)) (.node [2, 2, 2, 1] (.node [2, 2] .nil .nil) .nil)) (.node [2, 2, 1]
    (.node [2, 0] (.node [3, 3] .nil .nil) .nil) (.node [2, 0] (.node [2, 2, 1] .nil .nil) .nil)))
    (.node [2, 1] (.node [2, 2, 1] (.node [3] (.node [2, 2, 1] .nil .nil) .nil)
    (.node [2, 2, 2, 2, 2, 2, 1] (.node [2, 1] .nil .nil) .nil))
    (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0] (.node [2] (.node [2, 0] .nil .nil) .nil)
    (.node [2, 2] (.node [3] .nil .nil) .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffc (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0fff7 .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0fff7 .nil .nil) .nil) (.node 0x6dff81ffc0fff6
    (.node 0x6dff81ffc0fffd .nil .nil) .nil))) (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe
    (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fff5 .nil .nil) .nil) (.node 0x6dff81ffc0fe7f
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)) (.node 0x6dff81ffc0f1fe (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0fff6 .nil .nil) .nil) (.node 0x6dff81ffc0fff7
    (.node 0x6dff81ffc0ffff .nil .nil) .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b23 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 65) (xorR32R32Effect (π.pc code 65) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 65) (fun s => s.RIP = (π.pc code 65)) (xorR32R32Effect (π.pc code 65) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 66) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 66) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 66) (ForAllInputs (DataRetPre (π.pc code 66))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b22 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 64) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 64) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 64) (ForAllInputs (DataRetPre (π.pc code 64))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b21 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 61) (movzxR32M8Effect (π.pc code 61) 3 1 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 61) (ForAllInputs (DataLoadPre (π.pc code 61) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 61) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 61) 3 1 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 62) (cmpR32R32Effect (π.pc code 62) 2 1 6) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 6] []) (.flag .ZF)) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 62) (fun s => s.RIP = (π.pc code 62)) (cmpR32R32Effect (π.pc code 62) 2 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 19, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 22, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b20 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 59) (testR64R64Effect (π.pc code 59) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 59) (fun s => s.RIP = (π.pc code 59)) (testR64R64Effect (π.pc code 59) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 23, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 21, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b19 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 57) (addR64Imm8Effect (π.pc code 57) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 57) (fun s => s.RIP = (π.pc code 57)) (addR64Imm8Effect (π.pc code 57) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 58) (subR64Imm8Effect (π.pc code 58) 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 58) (fun s => s.RIP = (π.pc code 58)) (subR64Imm8Effect (π.pc code 58) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b18 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 55) (xorR32R32Effect (π.pc code 55) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 55) (fun s => s.RIP = (π.pc code 55)) (xorR32R32Effect (π.pc code 55) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 17, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 53) (popR64Effect (π.pc code 53) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 56) (.out (π.pc code 53) (popR64Effect (π.pc code 53) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 53) (ForAllInputs (DataPopPre (π.pc code 53))) (popR64Effect (π.pc code 53) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 58) (.out (π.pc code 54) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[56]
    (.letOp (n := 59) (.out (π.pc code 54) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[56]
    (.letOp (n := 60) (.exec (π.pc code 54) (ForAllInputs (DataRetPre (π.pc code 54))) (retEffect) (Reg.operands [.gpr 4] [])) #v[56]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 50) (movzxR32M8Effect (π.pc code 50) 3 1 (.base 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 50) (ForAllInputs (DataLoadPre (π.pc code 50) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 50) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 50) 3 1 (.base 0 .none)) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 51) (cmpR32R32Effect (π.pc code 51) 2 1 6) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 6] []) (.flag .ZF)) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (cmpR32R32Effect (π.pc code 51) 2 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 14, RegMap.args [(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 55), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b15 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (testR64R64Effect (π.pc code 48) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (testR64R64Effect (π.pc code 48) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 18, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 16, RegMap.args [(0, 0), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (addR64Imm8Effect (π.pc code 46) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (addR64Imm8Effect (π.pc code 46) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 47) (subR64Imm8Effect (π.pc code 47) 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (subR64Imm8Effect (π.pc code 47) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 55), (1, 1), (2, 57), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movR64R64Effect (π.pc code 44) 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movR64R64Effect (π.pc code 44) 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 55), (1, 1), (2, 2), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (movR64M64Effect (π.pc code 37) 7 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 37) (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 37) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 37) 7 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 38) (xorR64R64Effect (π.pc code 38) 7 9) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 9] []) (.reg (.gpr 7))) #v[55, 9]
    (.letOp (n := 58) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (xorR64R64Effect (π.pc code 38) 7 9) (Reg.operands [.gpr 7, .gpr 9] [])) #v[55, 9]
    (.letOp (n := 59) (.out (π.pc code 39) (leaR64Effect (π.pc code 39) 8 (.sib 7 (some 3) 0 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7, .gpr 3] []) (.reg (.gpr 8))) #v[57, 3]
    (.letOp (n := 60) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (leaR64Effect (π.pc code 39) 8 (.sib 7 (some 3) 0 .none)) (Reg.operands [.gpr 7, .gpr 3] [])) #v[57, 3]
    (.letOp (n := 61) (.out (π.pc code 40) (notR64Effect (π.pc code 40) 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (notR64Effect (π.pc code 40) 7) (Reg.operands [.gpr 7] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 41) (andR64R64Effect (π.pc code 41) 7 8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 8] []) (.reg (.gpr 7))) #v[61, 59]
    (.letOp (n := 64) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (andR64R64Effect (π.pc code 41) 7 8) (Reg.operands [.gpr 7, .gpr 8] [])) #v[61, 59]
    (.letOp (n := 65) (.out (π.pc code 42) (testR64R64Effect (π.pc code 42) 7 11) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 11] []) (.flag .ZF)) #v[63, 11]
    (.letOp (n := 66) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (testR64R64Effect (π.pc code 42) 7 11) (Reg.operands [.gpr 7, .gpr 11] [])) #v[63, 11]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 63), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 13, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 63), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (movR64R64Effect (π.pc code 33) 2 10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movR64R64Effect (π.pc code 33) 2 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 34) (subR64R64Effect (π.pc code 34) 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 1] []) (.reg (.gpr 2))) #v[55, 1]
    (.letOp (n := 58) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (subR64R64Effect (π.pc code 34) 2 1) (Reg.operands [.gpr 2, .gpr 1] [])) #v[55, 1]
    (.letOp (n := 59) (.out (π.pc code 35) (cmpR64R64Effect (π.pc code 35) 1 0) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 0] []) (.flag .ZF)) #v[1, 0]
    (.letOp (n := 60) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (cmpR64R64Effect (π.pc code 35) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 0]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 15, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 12, RegMap.args [(0, 0), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (addR64Imm8Effect (π.pc code 32) 1 0x8) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (addR64Imm8Effect (π.pc code 32) 1 0x8) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 0), (1, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movR64R64Effect (π.pc code 30) 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (movR64R64Effect (π.pc code 30) 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 20, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 29) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 29) (ForAllInputs (DataRetPre (π.pc code 29))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (xorR32R32Effect (π.pc code 26) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (xorR32R32Effect (π.pc code 26) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 27) (testR64R64Effect (π.pc code 27) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (testR64R64Effect (π.pc code 27) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 8, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (movR64Imm64Effect (π.pc code 15) 0 0x101010101010101) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64Imm64Effect (π.pc code 15) 0 0x101010101010101) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 16) (movsxdR64R32Effect (π.pc code 16) 3 9 6) (EffectPart.reads (.reg (.gpr 9)) [.gpr 6] []) (.reg (.gpr 9))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movsxdR64R32Effect (π.pc code 16) 3 9 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 17) (pushR64Effect (π.pc code 17) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 60) (.exec (π.pc code 17) (ForAllInputs (DataPushPre (π.pc code 17))) (pushR64Effect (π.pc code 17) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 61) (.out (π.pc code 18) (leaR64Effect (π.pc code 18) 10 (.sib 1 (some 2) 0 .none)) (EffectPart.reads (.reg (.gpr 10)) [.gpr 1, .gpr 2] []) (.reg (.gpr 10))) #v[1, 2]
    (.letOp (n := 62) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (leaR64Effect (π.pc code 18) 10 (.sib 1 (some 2) 0 .none)) (Reg.operands [.gpr 1, .gpr 2] [])) #v[1, 2]
    (.letOp (n := 63) (.out (π.pc code 19) (movR64Imm64Effect (π.pc code 19) 3 0xfefefefefefefeff) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64Imm64Effect (π.pc code 19) 3 0xfefefefefefefeff) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 20) (imulR64R64Effect (π.pc code 20) 4 9 0) (EffectPart.reads (.reg (.gpr 9)) [.gpr 9, .gpr 0] []) (.reg (.gpr 9))) #v[57, 55]
    (.letOp (n := 66) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (imulR64R64Effect (π.pc code 20) 4 9 0) (Reg.operands [.gpr 9, .gpr 0] [])) #v[57, 55]
    (.letOp (n := 67) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 68) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 69) (.out (π.pc code 22) (movR64Imm64Effect (π.pc code 22) 11 0x8080808080808080) (EffectPart.reads (.reg (.gpr 11)) [] []) (.reg (.gpr 11))) #v[]
    (.letOp (n := 70) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64Imm64Effect (π.pc code 22) 11 0x8080808080808080) (Reg.operands [] [])) #v[]
    (.letOp (n := 71) (.out (π.pc code 23) (andR64Imm8Effect (π.pc code 23) 0 0xf8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (andR64Imm8Effect (π.pc code 23) 0 0xf8) (Reg.operands [.gpr 0] [])) #v[67]
    (.letOp (n := 73) (.out (π.pc code 24) (addR64R64Effect (π.pc code 24) 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 1] []) (.reg (.gpr 0))) #v[71, 1]
    (.letOp (n := 74) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (addR64R64Effect (π.pc code 24) 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[71, 1]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 73), (1, 1), (2, 2), (3, 63), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 65), (10, 61), (11, 69), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 75⟩)))))))))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movzxR32M8Effect (π.pc code 12) 3 0 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 12) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 12) 3 0 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 13) (cmpR32R32Effect (π.pc code 13) 2 0 6) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 6] []) (.flag .ZF)) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (cmpR32R32Effect (π.pc code 13) 2 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 9, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 6, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movzxR32M8Effect (π.pc code 9) 3 0 (.base 1 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.base 1 .none) s ((π.pc code 9) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 9) 3 0 (.base 1 .none)) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 10) (cmpR32R32Effect (π.pc code 10) 2 0 6) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 6] []) (.flag .ZF)) #v[55, 6]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (cmpR32R32Effect (π.pc code 10) 2 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (testR64R64Effect (π.pc code 7) 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (testR64R64Effect (π.pc code 7) 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 23, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (testR8Imm8LowEffect (π.pc code 5) 1 0x7) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR8Imm8LowEffect (π.pc code 5) 1 0x7) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 3, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (addR64Imm8Effect (π.pc code 3) 1 0x1) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (addR64Imm8Effect (π.pc code 3) 1 0x1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 4) (subR64Imm8Effect (π.pc code 4) 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (subR64Imm8Effect (π.pc code 4) 2 0x1) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 2, RegMap.args [(1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 1 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (movzxR32R8Effect (π.pc code 1) 4 6 6) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movzxR32R8Effect (π.pc code 1) 4 6 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 2, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) (.node
    (b23 π) .nil .nil)) (.node (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node
    (b9 π) (.node (b17 π) .nil .nil) .nil) (.node (b13 π) (.node (b21 π) .nil .nil) .nil))) (.node
    (b2 π) (.node (b4 π) (.node (b8 π) (.node (b16 π) .nil .nil) .nil) (.node (b12 π) (.node
    (b20 π) .nil .nil) .nil)) (.node (b6 π) (.node (b10 π) (.node (b18 π) .nil .nil) .nil) (.node
    (b14 π) (.node (b22 π) .nil .nil) .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"memchr", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40c180 : Nat := 0
noncomputable abbrev block_0x40c189 : Nat := 1
noncomputable abbrev block_0x40c191 : Nat := 2
noncomputable abbrev block_0x40c196 : Nat := 3
noncomputable abbrev block_0x40c19f : Nat := 4
noncomputable abbrev block_0x40c1a6 : Nat := 5
noncomputable abbrev block_0x40c1ad : Nat := 6
noncomputable abbrev block_0x40c1e3 : Nat := 7
noncomputable abbrev block_0x40c1ea : Nat := 8
noncomputable abbrev block_0x40c1eb : Nat := 9
noncomputable abbrev block_0x40c200 : Nat := 10
noncomputable abbrev block_0x40c204 : Nat := 11
noncomputable abbrev block_0x40c20f : Nat := 12
noncomputable abbrev block_0x40c224 : Nat := 13
noncomputable abbrev block_0x40c240 : Nat := 14
noncomputable abbrev block_0x40c248 : Nat := 15
noncomputable abbrev block_0x40c24d : Nat := 16
noncomputable abbrev block_0x40c254 : Nat := 17
noncomputable abbrev block_0x40c256 : Nat := 18
noncomputable abbrev block_0x40c260 : Nat := 19
noncomputable abbrev block_0x40c268 : Nat := 20
noncomputable abbrev block_0x40c26d : Nat := 21
noncomputable abbrev block_0x40c274 : Nat := 22
noncomputable abbrev block_0x40c275 : Nat := 23

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 24 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 24 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.memchr
