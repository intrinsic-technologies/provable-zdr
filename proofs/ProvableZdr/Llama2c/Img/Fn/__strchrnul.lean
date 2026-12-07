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
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Not
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__strchrnul

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x89, 0xF1, 0x53, 0x48, 0x89, 0xFB, 0x81, 0xE1, 0xFF, 0x00, 0x00, 0x00, 0x74, 0x16, 0xF6, 0xC3,
    0x07, 0x74, 0x1E, 0x0F, 0xB6, 0x03, 0x84, 0xC0, 0x74, 0x12, 0x39, 0xC8, 0x74, 0x0E, 0x48, 0x83,
    0xC3, 0x01, 0xEB, 0xEA, 0xE8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x01, 0xC3, 0x48, 0x89, 0xD8, 0x5B,
    0xC3, 0x48, 0xB8, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x01, 0x4C, 0x63, 0xC1, 0x48, 0xBF,
    0xFF, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0xFE, 0x49, 0xB9, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x4C, 0x0F, 0xAF, 0xC0, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E, 0x0F,
    0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x8B, 0x13, 0x48, 0x89, 0xD6, 0x48, 0x8D, 0x04, 0x3A, 0x48, 0xF7, 0xD2, 0x4C, 0x31, 0xC6,
    0x48, 0x21, 0xD0, 0x48, 0x89, 0xF2, 0x48, 0x01, 0xFE, 0x48, 0xF7, 0xD2, 0x48, 0x21, 0xF2, 0x48,
    0x09, 0xD0, 0x4C, 0x85, 0xC8, 0x75, 0x0D, 0x48, 0x83, 0xC3, 0x08, 0xEB, 0xD3, 0x0F, 0x1F, 0x00,
    0x48, 0x83, 0xC3, 0x01, 0x0F, 0xB6, 0x03, 0x84, 0xC0, 0x0F, 0x84, 0x6D, 0xFF, 0xFF, 0xFF, 0x39,
    0xC8, 0x75, 0xED, 0xE9, 0x64, 0xFF, 0xFF, 0xFF]
  instrs := [(0x0, 2), (0x2, 1), (0x3, 3), (0x6, 6), (0xc, 2), (0xe, 3), (0x11, 2), (0x13, 3),
    (0x16, 2), (0x18, 2), (0x1a, 2), (0x1c, 2), (0x1e, 4), (0x22, 2), (0x24, 5), (0x29, 3),
    (0x2c, 3), (0x2f, 1), (0x30, 1), (0x31, 10), (0x3b, 3), (0x3e, 10), (0x48, 10), (0x52, 4),
    (0x56, 11), (0x61, 11), (0x6c, 11), (0x77, 9), (0x80, 3), (0x83, 3), (0x86, 4), (0x8a, 3),
    (0x8d, 3), (0x90, 3), (0x93, 3), (0x96, 3), (0x99, 3), (0x9c, 3), (0x9f, 3), (0xa2, 3),
    (0xa5, 2), (0xa7, 4), (0xab, 2), (0xb0, 4), (0xb4, 3), (0xb7, 2), (0xb9, 6), (0xbf, 2),
    (0xc1, 2), (0xc3, 5)]
  relocs := [⟨0x25, .plt32, "strlen", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x6 (.node 0x13 (.node 0x29 (.node 0x8a .nil .nil)
    (.node 0xbf .nil .nil)) (.node 0x52 (.node 0xa2 .nil .nil) .nil)) (.node 0x1c (.node 0x31
    (.node 0x96 .nil .nil) .nil) (.node 0x77 (.node 0xb0 .nil .nil) .nil))) (.node 0xe (.node 0x18
    (.node 0x2f (.node 0x90 .nil .nil) (.node 0xc3 .nil .nil)) (.node 0x61
    (.node 0xa7 .nil .nil) .nil)) (.node 0x22 (.node 0x3e (.node 0x9c .nil .nil) .nil) (.node 0x83
    (.node 0xb7 .nil .nil) .nil)))) (.node 0x3 (.node 0xc (.node 0x16 (.node 0x2c
    (.node 0x8d .nil .nil) (.node 0xc1 .nil .nil)) (.node 0x56 (.node 0xa5 .nil .nil) .nil))
    (.node 0x1e (.node 0x3b (.node 0x99 .nil .nil) .nil) (.node 0x80
    (.node 0xb4 .nil .nil) .nil))) (.node 0x11 (.node 0x1a (.node 0x30
    (.node 0x93 .nil .nil) .nil) (.node 0x6c (.node 0xab .nil .nil) .nil)) (.node 0x24 (.node 0x48
    (.node 0x9f .nil .nil) .nil) (.node 0x86 (.node 0xb9 .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0x5 (.node 0xa (.node 0x10 .nil .nil) (.node 0x2b .nil .nil))
    (.node 0xe (.node 0x1c .nil .nil) (.node 0x2f .nil .nil))) (.node 0x7 (.node 0xc
    (.node 0x13 .nil .nil) (.node 0x2c .nil .nil)) (.node 0xf (.node 0x29 .nil .nil)
    (.node 0x31 .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 3, 1] (.node [2, 1] (.node [2, 1] (.node [2, 3, 3] .nil .nil)
    (.node [2] .nil .nil)) (.node [3] (.node [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] .nil .nil)
    (.node [2, 1] .nil .nil))) (.node [2, 2, 1] (.node [2, 0]
    (.node [2, 2, 2, 2, 2, 1, 1, 1, 1] .nil .nil) (.node [2, 2, 1] .nil .nil)) (.node [2]
    (.node [2, 0] .nil .nil) (.node [0] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffe .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffba .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)))
    (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0fc3a .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil)) (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0ffba .nil .nil)
    (.node 0x6dff81ffc0fffe .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b14 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 7, RegMap.args (entryMap (live 14)) 55⟩)

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 47) (cmpR32R32Effect (π.pc code 47) 2 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[0, 1]
    (.letOp (n := 56) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (cmpR32R32Effect (π.pc code 47) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 1]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 14, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movzxR32M8Effect (π.pc code 44) 3 0 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 44) (ForAllInputs (DataLoadPre (π.pc code 44) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 44) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 44) 3 0 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 45) (testR8R8Effect (π.pc code 45) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (testR8R8Effect (π.pc code 45) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 13, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 43) (addR64Imm8Effect (π.pc code 43) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 43) (fun s => s.RIP = (π.pc code 43)) (addR64Imm8Effect (π.pc code 43) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 12, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (addR64Imm8Effect (π.pc code 41) 3 0x8) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (addR64Imm8Effect (π.pc code 41) 3 0x8) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 9, RegMap.args [(1, 1), (3, 55), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 28) (movR64M64Effect (π.pc code 28) 2 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 3] []) (.reg (.gpr 2))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 28) (ForAllInputs (DataLoadPre (π.pc code 28) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 28) + BitVec.ofNat 64 3)) 8)) (movR64M64Effect (π.pc code 28) 2 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 29) (movR64R64Effect (π.pc code 29) 6 2) (EffectPart.reads (.reg (.gpr 6)) [.gpr 2] []) (.reg (.gpr 6))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR64R64Effect (π.pc code 29) 6 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 30) (leaR64Effect (π.pc code 30) 0 (.sib 2 (some 7) 0 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 7] []) (.reg (.gpr 0))) #v[55, 7]
    (.letOp (n := 60) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (leaR64Effect (π.pc code 30) 0 (.sib 2 (some 7) 0 .none)) (Reg.operands [.gpr 2, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 61) (.out (π.pc code 31) (notR64Effect (π.pc code 31) 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (notR64Effect (π.pc code 31) 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 32) (xorR64R64Effect (π.pc code 32) 6 8) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 8] []) (.reg (.gpr 6))) #v[57, 8]
    (.letOp (n := 64) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (xorR64R64Effect (π.pc code 32) 6 8) (Reg.operands [.gpr 6, .gpr 8] [])) #v[57, 8]
    (.letOp (n := 65) (.out (π.pc code 33) (andR64R64Effect (π.pc code 33) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[59, 61]
    (.letOp (n := 66) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (andR64R64Effect (π.pc code 33) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[59, 61]
    (.letOp (n := 67) (.out (π.pc code 34) (movR64R64Effect (π.pc code 34) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6] []) (.reg (.gpr 2))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (movR64R64Effect (π.pc code 34) 2 6) (Reg.operands [.gpr 6] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 35) (addR64R64Effect (π.pc code 35) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7] []) (.reg (.gpr 6))) #v[63, 7]
    (.letOp (n := 70) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (addR64R64Effect (π.pc code 35) 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[63, 7]
    (.letOp (n := 71) (.out (π.pc code 36) (notR64Effect (π.pc code 36) 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[67]
    (.letOp (n := 72) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (notR64Effect (π.pc code 36) 2) (Reg.operands [.gpr 2] [])) #v[67]
    (.letOp (n := 73) (.out (π.pc code 37) (andR64R64Effect (π.pc code 37) 2 6) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 6] []) (.reg (.gpr 2))) #v[71, 69]
    (.letOp (n := 74) (.exec (π.pc code 37) (fun s => s.RIP = (π.pc code 37)) (andR64R64Effect (π.pc code 37) 2 6) (Reg.operands [.gpr 2, .gpr 6] [])) #v[71, 69]
    (.letOp (n := 75) (.out (π.pc code 38) (orR64R64Effect (π.pc code 38) 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[65, 73]
    (.letOp (n := 76) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (orR64R64Effect (π.pc code 38) 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[65, 73]
    (.letOp (n := 77) (.out (π.pc code 39) (testR64R64Effect (π.pc code 39) 0 9) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 9] []) (.flag .ZF)) #v[75, 9]
    (.letOp (n := 78) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (testR64R64Effect (π.pc code 39) 0 9) (Reg.operands [.gpr 0, .gpr 9] [])) #v[75, 9]
    (.letOp (n := 79) (.pure (condOp 5)) #v[77]
    (.terminate (.condBr (Fin.last 79) ⟨.local 12, RegMap.args [(0, 75), (1, 1), (2, 73), (3, 3), (4, 4), (5, 5), (6, 69), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩ ⟨.local 10, RegMap.args [(0, 75), (1, 1), (2, 73), (3, 3), (4, 4), (5, 5), (6, 69), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 77), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 80⟩))))))))))))))))))))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR64Imm64Effect (π.pc code 19) 0 0x101010101010101) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR64Imm64Effect (π.pc code 19) 0 0x101010101010101) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 20) (movsxdR64R32Effect (π.pc code 20) 3 8 1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 1] []) (.reg (.gpr 8))) #v[1]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movsxdR64R32Effect (π.pc code 20) 3 8 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 59) (.out (π.pc code 21) (movR64Imm64Effect (π.pc code 21) 7 0xfefefefefefefeff) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR64Imm64Effect (π.pc code 21) 7 0xfefefefefefefeff) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 22) (movR64Imm64Effect (π.pc code 22) 9 0x8080808080808080) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movR64Imm64Effect (π.pc code 22) 9 0x8080808080808080) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 23) (imulR64R64Effect (π.pc code 23) 4 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 0] []) (.reg (.gpr 8))) #v[57, 55]
    (.letOp (n := 64) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (imulR64R64Effect (π.pc code 23) 4 8 0) (Reg.operands [.gpr 8, .gpr 0] [])) #v[57, 55]
    (.letOp (n := 65) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (fun _ => nopEffect (π.pc code 24) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 66) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (fun _ => nopEffect (π.pc code 25) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (fun _ => nopEffect (π.pc code 26) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 68) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (fun _ => nopEffect (π.pc code 27) 9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 9, RegMap.args [(0, 55), (1, 1), (3, 3), (4, 4), (5, 5), (7, 59), (8, 63), (9, 61), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 17) (popR64Effect (π.pc code 17) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.out (π.pc code 17) (popR64Effect (π.pc code 17) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 17) (ForAllInputs (DataPopPre (π.pc code 17))) (popR64Effect (π.pc code 17) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[58]
    (.letOp (n := 61) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 18) (ForAllInputs (DataRetPre (π.pc code 18))) (retEffect) (Reg.operands [.gpr 4] [])) #v[58]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (addR64R64Effect (π.pc code 15) 3 0) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3, .gpr 0] []) (.reg (.gpr 3))) #v[3, 0]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (addR64R64Effect (π.pc code 15) 3 0) (Reg.operands [.gpr 3, .gpr 0] [])) #v[3, 0]
    (.terminate (.br ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 15)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 14) (ForAllInputs (DataPushPre (π.pc code 14))) (callEffect (fun _ => (π.sym "strlen")) (π.pc code 15)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 15⟩) #v[]
    (.terminate (.call ⟨.fn "strlen", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (addR64Imm8Effect (π.pc code 12) 3 0x1) (EffectPart.reads (.reg (.gpr 3)) [.gpr 3] []) (.reg (.gpr 3))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (addR64Imm8Effect (π.pc code 12) 3 0x1) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 1, RegMap.args [(1, 1), (2, 2), (3, 55), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (cmpR32R32Effect (π.pc code 10) 2 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[0, 1]
    (.letOp (n := 56) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (cmpR32R32Effect (π.pc code 10) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[0, 1]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movzxR32M8Effect (π.pc code 7) 3 0 (.base 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 3 .none) s ((π.pc code 7) + BitVec.ofNat 64 3)) 1)) (movzxR32M8Effect (π.pc code 7) 3 0 (.base 3 .none)) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.out (π.pc code 8) (testR8R8Effect (π.pc code 8) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (testR8R8Effect (π.pc code 8) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (testR8Imm8LowEffect (π.pc code 5) 3 0x7) (EffectPart.reads (.flag .ZF) [.gpr 3] []) (.flag .ZF)) #v[3]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testR8Imm8LowEffect (π.pc code 5) 3 0x7) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 8, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 2, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32R32Effect (π.pc code 0) 2 1 6) (EffectPart.reads (.reg (.gpr 1)) [.gpr 6] []) (.reg (.gpr 1))) #v[6]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR32R32Effect (π.pc code 0) 2 1 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 57) (.out (π.pc code 1) (pushR64Effect (π.pc code 1) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (pushR64Effect (π.pc code 1) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 3 7) (EffectPart.reads (.reg (.gpr 3)) [.gpr 7] []) (.reg (.gpr 3))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 3 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (andR32Imm32Effect (π.pc code 3) 6 1 0xff) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.out (π.pc code 3) (andR32Imm32Effect (π.pc code 3) 6 1 0xff) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[55]
    (.letOp (n := 63) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (andR32Imm32Effect (π.pc code 3) 6 1 0xff) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 64) (.pure (condOp 4)) #v[62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 5, RegMap.args [(0, 0), (1, 61), (2, 2), (3, 59), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 61), (2, 2), (3, 59), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 62), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) (.node (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π)
    (.node (b8 π) .nil .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) .nil .nil)
    (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__strchrnul", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40c2c0 : Nat := 0
noncomputable abbrev block_0x40c2ce : Nat := 1
noncomputable abbrev block_0x40c2d3 : Nat := 2
noncomputable abbrev block_0x40c2da : Nat := 3
noncomputable abbrev block_0x40c2de : Nat := 4
noncomputable abbrev block_0x40c2e4 : Nat := 5
noncomputable abbrev block_0x40c2e9 : Nat := 6
noncomputable abbrev block_0x40c2ec : Nat := 7
noncomputable abbrev block_0x40c2f1 : Nat := 8
noncomputable abbrev block_0x40c340 : Nat := 9
noncomputable abbrev block_0x40c367 : Nat := 10
noncomputable abbrev block_0x40c370 : Nat := 11
noncomputable abbrev block_0x40c374 : Nat := 12
noncomputable abbrev block_0x40c37f : Nat := 13
noncomputable abbrev block_0x40c383 : Nat := 14

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 15 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 15 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__strchrnul
