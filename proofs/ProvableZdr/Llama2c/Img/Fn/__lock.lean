/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cmpxchg
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsx
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xadd
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__lock

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x0F, 0xBE, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC9, 0x74, 0x1A, 0x31, 0xC0, 0xBA, 0x01, 0x00,
    0x00, 0x80, 0xF0, 0x0F, 0xB1, 0x17, 0x89, 0xC2, 0x85, 0xC9, 0x78, 0x0A, 0xBE, 0x0B, 0x00, 0x00,
    0x00, 0x85, 0xC0, 0x75, 0x20, 0xC3, 0xC6, 0x05, 0x00, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xED, 0x8D,
    0x8A, 0xFF, 0xFF, 0xFF, 0x7F, 0x41, 0x89, 0xD0, 0x89, 0xC8, 0xF0, 0x44, 0x0F, 0xB1, 0x07, 0x89,
    0xC2, 0x39, 0xC1, 0x74, 0xE0, 0x83, 0xEE, 0x01, 0x74, 0x0F, 0x85, 0xD2, 0x78, 0xE1, 0x44, 0x8D,
    0x82, 0x01, 0x00, 0x00, 0x80, 0x89, 0xD1, 0xEB, 0xDF, 0x41, 0xB8, 0x01, 0x00, 0x00, 0x00, 0xF0,
    0x44, 0x0F, 0xC1, 0x07, 0x41, 0xB9, 0xCA, 0x00, 0x00, 0x00, 0x41, 0x83, 0xC0, 0x01, 0xEB, 0x1C,
    0x41, 0x8D, 0x90, 0xFF, 0xFF, 0xFF, 0x7F, 0x44, 0x8D, 0x82, 0x00, 0x00, 0x00, 0x80, 0x89, 0xD0,
    0xF0, 0x44, 0x0F, 0xB1, 0x07, 0x41, 0x89, 0xC0, 0x39, 0xC2, 0x74, 0x99, 0x44, 0x89, 0xC2, 0x45,
    0x85, 0xC0, 0x79, 0xE3, 0x49, 0x63, 0xD0, 0x45, 0x31, 0xD2, 0x4C, 0x89, 0xC8, 0xBE, 0x80, 0x00,
    0x00, 0x00, 0x0F, 0x05, 0x48, 0x83, 0xF8, 0xDA, 0x75, 0xC6, 0x31, 0xF6, 0x4C, 0x89, 0xC8, 0x0F,
    0x05, 0xEB, 0xBD]
  instrs := [(0x0, 7), (0x7, 2), (0x9, 2), (0xb, 2), (0xd, 5), (0x12, 4), (0x16, 2), (0x18, 2),
    (0x1a, 2), (0x1c, 5), (0x21, 2), (0x23, 2), (0x25, 1), (0x26, 7), (0x2d, 2), (0x2f, 6),
    (0x35, 3), (0x38, 2), (0x3a, 5), (0x3f, 2), (0x41, 2), (0x43, 2), (0x45, 3), (0x48, 2),
    (0x4a, 2), (0x4c, 2), (0x4e, 7), (0x55, 2), (0x57, 2), (0x59, 6), (0x5f, 5), (0x64, 6),
    (0x6a, 4), (0x6e, 2), (0x70, 7), (0x77, 7), (0x7e, 2), (0x80, 5), (0x85, 3), (0x88, 2),
    (0x8a, 2), (0x8c, 3), (0x8f, 3), (0x92, 2), (0x94, 3), (0x97, 3), (0x9a, 3), (0x9d, 5),
    (0xa2, 2), (0xa4, 4), (0xa8, 2), (0xaa, 2), (0xac, 3), (0xaf, 2), (0xb1, 2)]
  relocs := [⟨0x3, .pc32, "__libc", (-1)⟩, ⟨0x28, .pc32, "__libc", (-2)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x7 (.node 0xb (.node 0x18 (.node 0x2f (.node 0x64 .nil .nil)
    (.node 0x9d .nil .nil)) (.node 0x48 (.node 0x88 .nil .nil) .nil)) (.node 0x23 (.node 0x3f
    (.node 0x77 .nil .nil) (.node 0xaa .nil .nil)) (.node 0x55 (.node 0x92 .nil .nil) .nil)))
    (.node 0x12 (.node 0x1c (.node 0x38 (.node 0x6e .nil .nil) (.node 0xa4 .nil .nil)) (.node 0x4c
    (.node 0x8c .nil .nil) .nil)) (.node 0x26 (.node 0x43 (.node 0x80 .nil .nil)
    (.node 0xaf .nil .nil)) (.node 0x59 (.node 0x97 .nil .nil) .nil)))) (.node 0x9 (.node 0xd
    (.node 0x1a (.node 0x35 (.node 0x6a .nil .nil) (.node 0xa2 .nil .nil)) (.node 0x4a
    (.node 0x8a .nil .nil) .nil)) (.node 0x25 (.node 0x41 (.node 0x7e .nil .nil)
    (.node 0xac .nil .nil)) (.node 0x57 (.node 0x94 .nil .nil) .nil))) (.node 0x16 (.node 0x21
    (.node 0x3a (.node 0x70 .nil .nil) (.node 0xa8 .nil .nil)) (.node 0x4e
    (.node 0x8f .nil .nil) .nil)) (.node 0x2d (.node 0x45 (.node 0x85 .nil .nil)
    (.node 0xb1 .nil .nil)) (.node 0x5f (.node 0x9a .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0x3 (.node 0xc (.node 0x16 (.node 0x30 .nil .nil) .nil) (.node 0x22
    (.node 0x36 .nil .nil) .nil)) (.node 0xf (.node 0x1a (.node 0x33 .nil .nil) .nil)
    (.node 0x29 .nil .nil))) (.node 0x9 (.node 0xd (.node 0x18 (.node 0x31 .nil .nil) .nil)
    (.node 0x23 .nil .nil)) (.node 0x11 (.node 0x1d (.node 0x35 .nil .nil) .nil)
    (.node 0x2c .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 1] (.node [2, 2, 2, 2, 2, 1] (.node [3] (.node [3, 1] (.node [0] .nil .nil) .nil)
    (.node [2] (.node [0] .nil .nil) .nil)) (.node [2, 2] (.node [2, 2, 0]
    (.node [2, 2] .nil .nil) .nil) (.node [2, 2, 1] .nil .nil))) (.node [2, 2, 1] (.node [1, 0]
    (.node [2, 1] (.node [2, 1] .nil .nil) .nil) (.node [2, 2, 2, 2, 2, 1] .nil .nil))
    (.node [2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 0] (.node [0] .nil .nil) .nil)
    (.node [2, 2, 2, 2] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffd (.node 0x6dff81ffc0ffba (.node 0x6dff81ffc0ffff (.node 0x6dff81ffc0fefe
    (.node 0x6dff81ffc0f7fd .nil .nil) .nil) (.node 0x6dff81ffc0fffa
    (.node 0x6dff81ffc0fffa .nil .nil) .nil)) (.node 0x6dff81ffc0fefc (.node 0x6dff81ffc0fefc
    (.node 0x6dff81ffc0f7bc .nil .nil) .nil) (.node 0x6dff81ffc0fffa .nil .nil)))
    (.node 0x6dff81ffc0ffbf (.node 0x6dff81ffc0ffbf (.node 0x6dff81ffc0fefc
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0fefe .nil .nil))
    (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0fcfa (.node 0x6dff81ffc0f7fd .nil .nil) .nil)
    (.node 0x6dff81ffc0f3b8 .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b19 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 11, RegMap.args (entryMap (live 19)) 55⟩)

@[cfg_block] noncomputable def b18 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 18)) 55⟩ { target := .local 19, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b17 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 51) (xorR32R32Effect (π.pc code 51) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 51) (fun s => s.RIP = (π.pc code 51)) (xorR32R32Effect (π.pc code 51) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 52) (movR64R64Effect (π.pc code 52) 0 9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 9] []) (.reg (.gpr 0))) #v[9]
    (.letOp (n := 58) (.exec (π.pc code 52) (fun s => s.RIP = (π.pc code 52)) (movR64R64Effect (π.pc code 52) 0 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.terminate (.br ⟨.local 18, RegMap.args [(0, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b16 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 49) (cmpR64Imm8Effect (π.pc code 49) 0 0xda) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 49) (fun s => s.RIP = (π.pc code 49)) (cmpR64Imm8Effect (π.pc code 49) 0 0xda) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 17, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b15 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 15)) 55⟩ { target := .local 16, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (movsxdR64R32Effect (π.pc code 44) 3 2 8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 8] []) (.reg (.gpr 2))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 44) (fun s => s.RIP = (π.pc code 44)) (movsxdR64R32Effect (π.pc code 44) 3 2 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 45) (xorR32R32Effect (π.pc code 45) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (xorR32R32Effect (π.pc code 45) 3 10 10) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 46) (movR64R64Effect (π.pc code 46) 0 9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 9] []) (.reg (.gpr 0))) #v[9]
    (.letOp (n := 60) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (movR64R64Effect (π.pc code 46) 0 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 61) (.out (π.pc code 47) (movR32Imm32Effect (π.pc code 47) 5 6 0x80) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 47) (fun s => s.RIP = (π.pc code 47)) (movR32Imm32Effect (π.pc code 47) 5 6 0x80) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 15, RegMap.args [(0, 59), (2, 55), (3, 3), (4, 4), (5, 5), (6, 61), (7, 7), (8, 8), (9, 9), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 41) (movR32R32Effect (π.pc code 41) 3 2 8) (EffectPart.reads (.reg (.gpr 2)) [.gpr 8] []) (.reg (.gpr 2))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (movR32R32Effect (π.pc code 41) 3 2 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 42) (testR32R32Effect (π.pc code 42) 3 8 8) (EffectPart.reads (.flag .SF) [.gpr 8, .gpr 8] []) (.flag .SF)) #v[8, 8]
    (.letOp (n := 58) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (testR32R32Effect (π.pc code 42) 3 8 8) (Reg.operands [.gpr 8, .gpr 8] [])) #v[8, 8]
    (.letOp (n := 59) (.pure (condOp 9)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 12, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 14, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b12 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (leaR32Effect (π.pc code 35) 7 8 (.base 2 (.d32 0x80000000))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2] []) (.reg (.gpr 8))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (leaR32Effect (π.pc code 35) 7 8 (.base 2 (.d32 0x80000000))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 36) (movR32R32Effect (π.pc code 36) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movR32R32Effect (π.pc code 36) 2 0 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 37) (cmpxchgMRAtEffect (π.pc code 37) 5 32 8 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[55, 57, 7]
    (.letOp (n := 60) (.exec (π.pc code 37) (ForAllInputs (DataLockedRmwPre (π.pc code 37) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 37) + BitVec.ofNat 64 5)) 4)) (cmpxchgMRAtEffect (π.pc code 37) 5 32 8 (.base 7 .none)) (Reg.operands [.gpr 8, .gpr 0, .gpr 7] [])) #v[55, 57, 7]
    (.letOp (n := 61) (.out (π.pc code 38) (movR32R32Effect (π.pc code 38) 3 8 0) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (movR32R32Effect (π.pc code 38) 3 8 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 39) (cmpR32R32Effect (π.pc code 39) 2 2 0) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 0] []) (.flag .ZF)) #v[2, 59]
    (.letOp (n := 64) (.exec (π.pc code 39) (fun s => s.RIP = (π.pc code 39)) (cmpR32R32Effect (π.pc code 39) 2 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[2, 59]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 3, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 13, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 34) (leaR32Effect (π.pc code 34) 7 2 (.base 8 (.d32 0x7fffffff))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 8] []) (.reg (.gpr 2))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (leaR32Effect (π.pc code 34) 7 2 (.base 8 (.d32 0x7fffffff))) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 12, RegMap.args [(1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (movR32Imm32Effect (π.pc code 29) 6 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR32Imm32Effect (π.pc code 29) 6 8 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 30) (xaddMREffect (π.pc code 30) 5 32 8 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8, .gpr 7] []) (.reg (.gpr 8))) #v[55, 7]
    (.letOp (n := 58) (.exec (π.pc code 30) (ForAllInputs (DataLockedRmwPre (π.pc code 30) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 30) + BitVec.ofNat 64 5)) 4)) (xaddMREffect (π.pc code 30) 5 32 8 (.base 7 .none)) (Reg.operands [.gpr 8, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 59) (.out (π.pc code 31) (movR32Imm32Effect (π.pc code 31) 6 9 0xca) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (movR32Imm32Effect (π.pc code 31) 6 9 0xca) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 32) (addR32Imm8Effect (π.pc code 32) 4 8 0x1) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 62) (.exec (π.pc code 32) (fun s => s.RIP = (π.pc code 32)) (addR32Imm8Effect (π.pc code 32) 4 8 0x1) (Reg.operands [.gpr 8] [])) #v[57]
    (.terminate (.br ⟨.local 13, RegMap.args [(1, 1), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 61), (9, 59), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (leaR32Effect (π.pc code 26) 7 8 (.base 2 (.d32 0x80000001))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2] []) (.reg (.gpr 8))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (leaR32Effect (π.pc code 26) 7 8 (.base 2 (.d32 0x80000001))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 27) (movR32R32Effect (π.pc code 27) 2 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (movR32R32Effect (π.pc code 27) 2 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 6, RegMap.args [(1, 57), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 55), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (testR32R32Effect (π.pc code 24) 2 2 2) (EffectPart.reads (.flag .SF) [.gpr 2, .gpr 2] []) (.flag .SF)) #v[2, 2]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (testR32R32Effect (π.pc code 24) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 9, RegMap.args [(2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (subR32Imm8Effect (π.pc code 22) 3 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[6]
    (.letOp (n := 56) (.out (π.pc code 22) (subR32Imm8Effect (π.pc code 22) 3 6 0x1) (EffectPart.reads (.flag .ZF) [.gpr 6] []) (.flag .ZF)) #v[6]
    (.letOp (n := 57) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (subR32Imm8Effect (π.pc code 22) 3 6 0x1) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 58) (.pure (condOp 4)) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 10, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 8, RegMap.args [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR32R32Effect (π.pc code 17) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR32R32Effect (π.pc code 17) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 18) (cmpxchgMRAtEffect (π.pc code 18) 5 32 8 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[8, 55, 7]
    (.letOp (n := 58) (.exec (π.pc code 18) (ForAllInputs (DataLockedRmwPre (π.pc code 18) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 18) + BitVec.ofNat 64 5)) 4)) (cmpxchgMRAtEffect (π.pc code 18) 5 32 8 (.base 7 .none)) (Reg.operands [.gpr 8, .gpr 0, .gpr 7] [])) #v[8, 55, 7]
    (.letOp (n := 59) (.out (π.pc code 19) (movR32R32Effect (π.pc code 19) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32R32Effect (π.pc code 19) 2 2 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 20) (cmpR32R32Effect (π.pc code 20) 2 1 0) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 0] []) (.flag .ZF)) #v[1, 57]
    (.letOp (n := 62) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (cmpR32R32Effect (π.pc code 20) 2 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[1, 57]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 3, RegMap.args [(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 7, RegMap.args [(0, 57), (1, 1), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (leaR32Effect (π.pc code 15) 6 1 (.base 2 (.d32 0x7fffffff))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (leaR32Effect (π.pc code 15) 6 1 (.base 2 (.d32 0x7fffffff))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 16) (movR32R32Effect (π.pc code 16) 3 8 2) (EffectPart.reads (.reg (.gpr 8)) [.gpr 2] []) (.reg (.gpr 8))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR32R32Effect (π.pc code 16) 3 8 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.terminate (.br ⟨.local 6, RegMap.args [(1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 57), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 13) + BitVec.ofNat 64 7)) 1)) (movM8Imm8Effect (π.pc code 13) (.rip (π.rel32 code 1)) 0x0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 12) (ForAllInputs (DataRetPre (π.pc code 12))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR32Imm32Effect (π.pc code 9) 5 6 0xb) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR32Imm32Effect (π.pc code 9) 5 6 0xb) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 10) (testR32R32Effect (π.pc code 10) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (testR32R32Effect (π.pc code 10) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (xorR32R32Effect (π.pc code 3) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (xorR32R32Effect (π.pc code 3) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 4) (movR32Imm32Effect (π.pc code 4) 5 2 0x80000001) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR32Imm32Effect (π.pc code 4) 5 2 0x80000001) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 5) (cmpxchgMRAtEffect (π.pc code 5) 4 32 2 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[57, 55, 7]
    (.letOp (n := 60) (.exec (π.pc code 5) (ForAllInputs (DataLockedRmwPre (π.pc code 5) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 5) + BitVec.ofNat 64 4)) 4)) (cmpxchgMRAtEffect (π.pc code 5) 4 32 2 (.base 7 .none)) (Reg.operands [.gpr 2, .gpr 0, .gpr 7] [])) #v[57, 55, 7]
    (.letOp (n := 61) (.out (π.pc code 6) (movR32R32Effect (π.pc code 6) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR32R32Effect (π.pc code 6) 2 2 0) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 7) (testR32R32Effect (π.pc code 7) 2 1 1) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 1] []) (.flag .SF)) #v[1, 1]
    (.letOp (n := 64) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (testR32R32Effect (π.pc code 7) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 65) (.pure (condOp 8)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 4, RegMap.args [(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 2, RegMap.args [(0, 59), (1, 1), (2, 61), (3, 3), (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movsxR32M8Effect (π.pc code 0) 7 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 0) + BitVec.ofNat 64 7)) 1)) (movsxR32M8Effect (π.pc code 0) 7 1 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1) (testR32R32Effect (π.pc code 1) 2 1 1) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 1] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (testR32R32Effect (π.pc code 1) 2 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[55, 55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 3, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) (.node (b15 π) .nil .nil) .nil) (.node
    (b11 π) (.node (b19 π) .nil .nil) .nil)) (.node (b5 π) (.node (b9 π) (.node
    (b17 π) .nil .nil) .nil) (.node (b13 π) .nil .nil))) (.node (b2 π) (.node (b4 π) (.node (b8 π)
    (.node (b16 π) .nil .nil) .nil) (.node (b12 π) .nil .nil)) (.node (b6 π) (.node (b10 π) (.node
    (b18 π) .nil .nil) .nil) (.node (b14 π) .nil .nil))))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__lock", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40c590 : Nat := 0
noncomputable abbrev block_0x40c59b : Nat := 1
noncomputable abbrev block_0x40c5ac : Nat := 2
noncomputable abbrev block_0x40c5b5 : Nat := 3
noncomputable abbrev block_0x40c5b6 : Nat := 4
noncomputable abbrev block_0x40c5bf : Nat := 5
noncomputable abbrev block_0x40c5c8 : Nat := 6
noncomputable abbrev block_0x40c5d5 : Nat := 7
noncomputable abbrev block_0x40c5da : Nat := 8
noncomputable abbrev block_0x40c5de : Nat := 9
noncomputable abbrev block_0x40c5e9 : Nat := 10
noncomputable abbrev block_0x40c600 : Nat := 11
noncomputable abbrev block_0x40c607 : Nat := 12
noncomputable abbrev block_0x40c61c : Nat := 13
noncomputable abbrev block_0x40c624 : Nat := 14
noncomputable abbrev block_0x40c632 : Nat := 15
noncomputable abbrev block_0x40c634 : Nat := 16
noncomputable abbrev block_0x40c63a : Nat := 17
noncomputable abbrev block_0x40c63f : Nat := 18
noncomputable abbrev block_0x40c641 : Nat := 19

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 20 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 20 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__lock
