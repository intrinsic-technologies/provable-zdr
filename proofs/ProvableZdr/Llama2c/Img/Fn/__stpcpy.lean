/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__stpcpy

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x89, 0xF2, 0x48, 0x89, 0xF8, 0x48, 0x31, 0xFA, 0x83, 0xE2, 0x07, 0x75, 0x7A, 0x40, 0xF6,
    0xC6, 0x07, 0x74, 0x13, 0x0F, 0xB6, 0x16, 0x88, 0x10, 0x84, 0xD2, 0x74, 0x74, 0x48, 0x83, 0xC6,
    0x01, 0x48, 0x83, 0xC0, 0x01, 0xEB, 0xE7, 0x49, 0xB9, 0xFF, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE,
    0xFE, 0x49, 0xB8, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0xEB, 0x0E, 0x0F, 0x1F, 0x00,
    0x48, 0x89, 0x08, 0x48, 0x83, 0xC0, 0x08, 0x48, 0x83, 0xC6, 0x08, 0x48, 0x8B, 0x0E, 0x48, 0x89,
    0xCF, 0x4A, 0x8D, 0x14, 0x09, 0x48, 0xF7, 0xD7, 0x48, 0x21, 0xFA, 0x4C, 0x85, 0xC2, 0x74, 0xE0,
    0xEB, 0x26, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E,
    0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xC6, 0x01, 0x48, 0x83, 0xC0, 0x01, 0x0F, 0xB6, 0x16, 0x88, 0x10, 0x84, 0xD2, 0x75,
    0xEF, 0xC3]
  instrs := [(0x0, 3), (0x3, 3), (0x6, 3), (0x9, 3), (0xc, 2), (0xe, 4), (0x12, 2), (0x14, 3),
    (0x17, 2), (0x19, 2), (0x1b, 2), (0x1d, 4), (0x21, 4), (0x25, 2), (0x27, 10), (0x31, 10),
    (0x3b, 2), (0x40, 3), (0x43, 4), (0x47, 4), (0x4b, 3), (0x4e, 3), (0x51, 4), (0x55, 3),
    (0x58, 3), (0x5b, 3), (0x5e, 2), (0x60, 2), (0x80, 4), (0x84, 4), (0x88, 3), (0x8b, 2),
    (0x8d, 2), (0x8f, 2), (0x91, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0x9 (.node 0x14 (.node 0x31 (.node 0x8b .nil .nil) .nil)
    (.node 0x55 .nil .nil)) (.node 0x1d (.node 0x47 .nil .nil) (.node 0x60 .nil .nil))) (.node 0xe
    (.node 0x19 (.node 0x40 (.node 0x8f .nil .nil) .nil) (.node 0x5b .nil .nil)) (.node 0x25
    (.node 0x4e .nil .nil) (.node 0x84 .nil .nil)))) (.node 0x6 (.node 0xc (.node 0x17 (.node 0x3b
    (.node 0x8d .nil .nil) .nil) (.node 0x58 .nil .nil)) (.node 0x21 (.node 0x4b .nil .nil)
    (.node 0x80 .nil .nil))) (.node 0x12 (.node 0x1b (.node 0x43 (.node 0x91 .nil .nil) .nil)
    (.node 0x5e .nil .nil)) (.node 0x27 (.node 0x51 .nil .nil) (.node 0x88 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x5 (.node 0xb (.node 0x1b .nil .nil) .nil) (.node 0x11
    (.node 0x1e .nil .nil) .nil)) (.node 0x7 (.node 0xe (.node 0x1c .nil .nil) .nil) (.node 0x14
    (.node 0x22 .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 1] (.node [2, 1] (.node [2, 2, 0] (.node [0] .nil .nil) .nil)
    (.node [1, 2, 2] (.node [2, 1, 2, 1] .nil .nil) .nil)) (.node [2, 1, 2, 1] (.node [2, 2, 0]
    (.node [2, 2] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 2, 1] (.node [3] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0fffb
    (.node 0x6dff81ffc0fffb .nil .nil) .nil) (.node 0x6dff81ffc0ff7b
    (.node 0x6dff81ffc0fffb .nil .nil) .nil)) (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0fc79
    (.node 0x6dff81ffc0fffb .nil .nil) .nil) (.node 0x6dff81ffc0ff79
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 34) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 34) (ForAllInputs (DataRetPre (π.pc code 34))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movzxR32M8Effect (π.pc code 30) 3 2 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 30) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 30) 3 2 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 31) (ForAllInputs (DataStorePre (π.pc code 31) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 31) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 31) 2 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 58) (.out (π.pc code 32) (testR8R8Effect (π.pc code 32) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 59) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (testR8R8Effect (π.pc code 32) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 60) (.pure (condOp 5)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (addR64Imm8Effect (π.pc code 28) 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (addR64Imm8Effect (π.pc code 28) 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 29) (addR64Imm8Effect (π.pc code 29) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (addR64Imm8Effect (π.pc code 29) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b7 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 9, RegMap.args (entryMap (live 7)) 55⟩)

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR64M64Effect (π.pc code 20) 1 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 20) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 20) 1 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 21) (movR64R64Effect (π.pc code 21) 7 1) (EffectPart.reads (.reg (.gpr 7)) [.gpr 1] []) (.reg (.gpr 7))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64R64Effect (π.pc code 21) 7 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 22) (leaR64Effect (π.pc code 22) 2 (.sib 1 (some 9) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1, .gpr 9] []) (.reg (.gpr 2))) #v[55, 9]
    (.letOp (n := 60) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (leaR64Effect (π.pc code 22) 2 (.sib 1 (some 9) 0 .none)) (Reg.operands [.gpr 1, .gpr 9] [])) #v[55, 9]
    (.letOp (n := 61) (.out (π.pc code 23) (notR64Effect (π.pc code 23) 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (notR64Effect (π.pc code 23) 7) (Reg.operands [.gpr 7] [])) #v[57]
    (.letOp (n := 63) (.out (π.pc code 24) (andR64R64Effect (π.pc code 24) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7] []) (.reg (.gpr 2))) #v[59, 61]
    (.letOp (n := 64) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (andR64R64Effect (π.pc code 24) 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[59, 61]
    (.letOp (n := 65) (.out (π.pc code 25) (testR64R64Effect (π.pc code 25) 2 8) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 8] []) (.flag .ZF)) #v[63, 8]
    (.letOp (n := 66) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (testR64R64Effect (π.pc code 25) 2 8) (Reg.operands [.gpr 2, .gpr 8] [])) #v[63, 8]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 5, RegMap.args [(0, 0), (1, 55), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 55), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 61), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 17) + BitVec.ofNat 64 3)) 8)) (movM64R64Effect (π.pc code 17) 1 (.base 0 .none)) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 0]
    (.letOp (n := 56) (.out (π.pc code 18) (addR64Imm8Effect (π.pc code 18) 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (addR64Imm8Effect (π.pc code 18) 0 0x8) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.out (π.pc code 19) (addR64Imm8Effect (π.pc code 19) 6 0x8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 59) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (addR64Imm8Effect (π.pc code 19) 6 0x8) (Reg.operands [.gpr 6] [])) #v[6]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 56), (1, 1), (3, 3), (4, 4), (5, 5), (6, 58), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movR64Imm64Effect (π.pc code 14) 9 0xfefefefefefefeff) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64Imm64Effect (π.pc code 14) 9 0xfefefefefefefeff) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 15) (movR64Imm64Effect (π.pc code 15) 8 0x8080808080808080) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR64Imm64Effect (π.pc code 15) 8 0x8080808080808080) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 0), (3, 3), (4, 4), (5, 5), (6, 6), (8, 57), (9, 55), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (addR64Imm8Effect (π.pc code 11) 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (addR64Imm8Effect (π.pc code 11) 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 12) (addR64Imm8Effect (π.pc code 12) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 58) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (addR64Imm8Effect (π.pc code 12) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movzxR32M8Effect (π.pc code 7) 3 2 (.base 6 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 7) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 7) 3 2 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 8) (ForAllInputs (DataStorePre (π.pc code 8) (fun s => AddrMode.addr (.base 0 .none) s ((π.pc code 8) + BitVec.ofNat 64 2)) 1)) (movM8R8Effect (π.pc code 8) 2 2 (.base 0 .none)) (Reg.operands [.gpr 2, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 58) (.out (π.pc code 9) (testR8R8Effect (π.pc code 9) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 59) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (testR8R8Effect (π.pc code 9) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[55, 55]
    (.letOp (n := 60) (.pure (condOp 4)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (testR8Imm8Effect (π.pc code 5) 6 0x7) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR8Imm8Effect (π.pc code 5) 6 0x7) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 2 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (xorR64R64Effect (π.pc code 2) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 7] []) (.reg (.gpr 2))) #v[55, 7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (xorR64R64Effect (π.pc code 2) 2 7) (Reg.operands [.gpr 2, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 61) (.out (π.pc code 3) (andR32Imm8Effect (π.pc code 3) 3 2 0x7) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (andR32Imm8Effect (π.pc code 3) 3 2 0x7) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 63) (.pure (condOp 5)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 9, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 1, RegMap.args [(0, 57), (1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__stpcpy", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4109c0 : Nat := 0
noncomputable abbrev block_0x4109ce : Nat := 1
noncomputable abbrev block_0x4109d4 : Nat := 2
noncomputable abbrev block_0x4109dd : Nat := 3
noncomputable abbrev block_0x4109e7 : Nat := 4
noncomputable abbrev block_0x410a00 : Nat := 5
noncomputable abbrev block_0x410a0b : Nat := 6
noncomputable abbrev block_0x410a20 : Nat := 7
noncomputable abbrev block_0x410a40 : Nat := 8
noncomputable abbrev block_0x410a48 : Nat := 9
noncomputable abbrev block_0x410a51 : Nat := 10

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 11 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 11 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__stpcpy
