/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Instructions.MovSeg.Triple
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Cmpxchg
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Pop
import X86Proofs.Lift.Generated.Footprints.Push
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Seg
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__lockfile

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x8B, 0x8F, 0x8C, 0x00, 0x00, 0x00, 0x64, 0x48, 0x8B, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00, 0x44,
    0x8B, 0x40, 0x30, 0x81, 0xE1, 0xFF, 0xFF, 0xFF, 0xBF, 0x31, 0xC0, 0x44, 0x39, 0xC1, 0x74, 0x7F,
    0x48, 0x89, 0xFA, 0x48, 0x8D, 0xBF, 0x8C, 0x00, 0x00, 0x00, 0xF0, 0x44, 0x0F, 0xB1, 0x82, 0x8C,
    0x00, 0x00, 0x00, 0x41, 0x81, 0xC8, 0x00, 0x00, 0x00, 0x40, 0x85, 0xC0, 0x74, 0x5C, 0x53, 0x45,
    0x31, 0xC9, 0xBB, 0xCA, 0x00, 0x00, 0x00, 0xEB, 0x11, 0xB8, 0x01, 0x00, 0x00, 0x00, 0x5B, 0xC3,
    0x89, 0xC8, 0xF0, 0x0F, 0xB1, 0x17, 0x39, 0xC8, 0x74, 0x1E, 0x44, 0x89, 0xC8, 0xF0, 0x44, 0x0F,
    0xB1, 0x07, 0x89, 0xC1, 0x85, 0xC0, 0x74, 0xE1, 0x89, 0xCA, 0x81, 0xCA, 0x00, 0x00, 0x00, 0x40,
    0xF7, 0xC1, 0x00, 0x00, 0x00, 0x40, 0x74, 0xD8, 0x48, 0x63, 0xD2, 0x45, 0x31, 0xD2, 0x48, 0x89,
    0xD8, 0xBE, 0x80, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x48, 0x83, 0xF8, 0xDA, 0x75, 0xCC, 0x45, 0x31,
    0xD2, 0x31, 0xF6, 0x48, 0x89, 0xD8, 0x0F, 0x05, 0xEB, 0xC0, 0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3]
  instrs := [(0x0, 6), (0x6, 9), (0xf, 4), (0x13, 6), (0x19, 2), (0x1b, 3), (0x1e, 2), (0x20, 3),
    (0x23, 7), (0x2a, 9), (0x33, 7), (0x3a, 2), (0x3c, 2), (0x3e, 1), (0x3f, 3), (0x42, 5),
    (0x47, 2), (0x49, 5), (0x4e, 1), (0x4f, 1), (0x50, 2), (0x52, 4), (0x56, 2), (0x58, 2),
    (0x5a, 3), (0x5d, 5), (0x62, 2), (0x64, 2), (0x66, 2), (0x68, 2), (0x6a, 6), (0x70, 6),
    (0x76, 2), (0x78, 3), (0x7b, 3), (0x7e, 3), (0x81, 5), (0x86, 2), (0x88, 4), (0x8c, 2),
    (0x8e, 3), (0x91, 2), (0x93, 3), (0x96, 2), (0x98, 2), (0x9a, 5), (0x9f, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x6 (.node 0x13 (.node 0x20 (.node 0x42
    (.node 0x70 .nil .nil) .nil) (.node 0x58 (.node 0x8c .nil .nil) .nil)) (.node 0x3a (.node 0x4f
    (.node 0x7e .nil .nil) .nil) (.node 0x64 (.node 0x96 .nil .nil) .nil))) (.node 0x1b
    (.node 0x2a (.node 0x49 (.node 0x78 .nil .nil) .nil) (.node 0x5d (.node 0x91 .nil .nil) .nil))
    (.node 0x3e (.node 0x52 (.node 0x86 .nil .nil) .nil) (.node 0x68
    (.node 0x9a .nil .nil) .nil)))) (.node 0xf (.node 0x19 (.node 0x23 (.node 0x47
    (.node 0x76 .nil .nil) .nil) (.node 0x5a (.node 0x8e .nil .nil) .nil)) (.node 0x3c (.node 0x50
    (.node 0x81 .nil .nil) .nil) (.node 0x66 (.node 0x98 .nil .nil) .nil))) (.node 0x1e
    (.node 0x33 (.node 0x4e (.node 0x7b .nil .nil) .nil) (.node 0x62 (.node 0x93 .nil .nil) .nil))
    (.node 0x3f (.node 0x56 (.node 0x88 .nil .nil) .nil) (.node 0x6a
    (.node 0x9f .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0x7 (.node 0x11 (.node 0x21 .nil .nil) (.node 0x2b .nil .nil))
    (.node 0x18 (.node 0x26 .nil .nil) (.node 0x2d .nil .nil))) (.node 0xd (.node 0x14
    (.node 0x25 .nil .nil) (.node 0x2c .nil .nil)) (.node 0x1d (.node 0x28 .nil .nil)
    (.node 0x2e .nil .nil))))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 2, 2, 1] (.node [2, 3, 3]
    (.node [2, 2, 2, 2] .nil .nil) (.node [0] .nil .nil)) (.node [2, 2, 2, 2, 1]
    (.node [2, 1] .nil .nil) (.node [2] .nil .nil))) (.node [2, 2, 2, 0] (.node [2, 2, 2, 1]
    (.node [0] .nil .nil) (.node [0] .nil .nil)) (.node [2, 2, 2, 1] (.node [2, 2, 2] .nil .nil)
    (.node [3] .nil .nil))))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fefc (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0fff6
    (.node 0x6dff81ffc0f3bc .nil .nil) (.node 0x6dff81ffc0f7fd .nil .nil)) (.node 0x6dff81ffc0fffc
    (.node 0x6dff81ffc0fffd .nil .nil) (.node 0x6dff81ffc0fffe .nil .nil)))
    (.node 0x6dff81ffc0fdfc (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc0f7fd .nil .nil)
    (.node 0x6dff81ffc0fffc .nil .nil)) (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0f3bc .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil))))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b14 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 46) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 46) (ForAllInputs (DataRetPre (π.pc code 46))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b13 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 45) (movR32Imm32Effect (π.pc code 45) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 45) (fun s => s.RIP = (π.pc code 45)) (movR32Imm32Effect (π.pc code 45) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 14, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b12 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 5, RegMap.args (entryMap (live 12)) 55⟩)

@[cfg_block] noncomputable def b11 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 11)) 55⟩ { target := .local 12, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 40) (xorR32R32Effect (π.pc code 40) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 40) (fun s => s.RIP = (π.pc code 40)) (xorR32R32Effect (π.pc code 40) 3 10 10) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 41) (xorR32R32Effect (π.pc code 41) 2 6 6) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 41) (fun s => s.RIP = (π.pc code 41)) (xorR32R32Effect (π.pc code 41) 2 6 6) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 42) (movR64R64Effect (π.pc code 42) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (movR64R64Effect (π.pc code 42) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.terminate (.br ⟨.local 11, RegMap.args [(0, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 55), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (cmpR64Imm8Effect (π.pc code 38) 0 0xda) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 38) (fun s => s.RIP = (π.pc code 38)) (cmpR64Imm8Effect (π.pc code 38) 0 0xda) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 5)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 10, RegMap.args [(0, 0), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b8 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 8)) 55⟩ { target := .local 9, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (movsxdR64R32Effect (π.pc code 33) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (movsxdR64R32Effect (π.pc code 33) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 34) (xorR32R32Effect (π.pc code 34) 3 10 10) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 34) (fun s => s.RIP = (π.pc code 34)) (xorR32R32Effect (π.pc code 34) 3 10 10) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 35) (movR64R64Effect (π.pc code 35) 0 3) (EffectPart.reads (.reg (.gpr 0)) [.gpr 3] []) (.reg (.gpr 0))) #v[3]
    (.letOp (n := 60) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (movR64R64Effect (π.pc code 35) 0 3) (Reg.operands [.gpr 3] [])) #v[3]
    (.letOp (n := 61) (.out (π.pc code 36) (movR32Imm32Effect (π.pc code 36) 5 6 0x80) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (movR32Imm32Effect (π.pc code 36) 5 6 0x80) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 8, RegMap.args [(0, 59), (2, 55), (3, 3), (4, 4), (5, 5), (6, 61), (7, 7), (8, 8), (9, 9), (10, 57), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 29) (movR32R32Effect (π.pc code 29) 2 2 1) (EffectPart.reads (.reg (.gpr 2)) [.gpr 1] []) (.reg (.gpr 2))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR32R32Effect (π.pc code 29) 2 2 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 30) (orR32Imm32Effect (π.pc code 30) 6 2 0x40000000) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (orR32Imm32Effect (π.pc code 30) 6 2 0x40000000) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 31) (testR32Imm32Effect (π.pc code 31) 6 1 0x40000000) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 60) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (testR32Imm32Effect (π.pc code 31) 6 1 0x40000000) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 4, RegMap.args [(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 7, RegMap.args [(1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (movR32R32Effect (π.pc code 24) 3 0 9) (EffectPart.reads (.reg (.gpr 0)) [.gpr 9] []) (.reg (.gpr 0))) #v[9]
    (.letOp (n := 56) (.exec (π.pc code 24) (fun s => s.RIP = (π.pc code 24)) (movR32R32Effect (π.pc code 24) 3 0 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 57) (.out (π.pc code 25) (cmpxchgMRAtEffect (π.pc code 25) 5 32 8 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[8, 55, 7]
    (.letOp (n := 58) (.exec (π.pc code 25) (ForAllInputs (DataLockedRmwPre (π.pc code 25) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 25) + BitVec.ofNat 64 5)) 4)) (cmpxchgMRAtEffect (π.pc code 25) 5 32 8 (.base 7 .none)) (Reg.operands [.gpr 8, .gpr 0, .gpr 7] [])) #v[8, 55, 7]
    (.letOp (n := 59) (.out (π.pc code 26) (movR32R32Effect (π.pc code 26) 2 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (movR32R32Effect (π.pc code 26) 2 1 0) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 27) (testR32R32Effect (π.pc code 27) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[57, 57]
    (.letOp (n := 62) (.exec (π.pc code 27) (fun s => s.RIP = (π.pc code 27)) (testR32R32Effect (π.pc code 27) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[57, 57]
    (.letOp (n := 63) (.pure (condOp 4)) #v[61]
    (.terminate (.condBr (Fin.last 63) ⟨.local 3, RegMap.args [(0, 57), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ ⟨.local 6, RegMap.args [(0, 57), (1, 59), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movR32R32Effect (π.pc code 20) 2 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (movR32R32Effect (π.pc code 20) 2 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 57) (.out (π.pc code 21) (cmpxchgMRAtEffect (π.pc code 21) 4 32 2 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2, .gpr 0, .gpr 7] []) (.reg (.gpr 0))) #v[2, 55, 7]
    (.letOp (n := 58) (.exec (π.pc code 21) (ForAllInputs (DataLockedRmwPre (π.pc code 21) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 21) + BitVec.ofNat 64 4)) 4)) (cmpxchgMRAtEffect (π.pc code 21) 4 32 2 (.base 7 .none)) (Reg.operands [.gpr 2, .gpr 0, .gpr 7] [])) #v[2, 55, 7]
    (.letOp (n := 59) (.out (π.pc code 22) (cmpR32R32Effect (π.pc code 22) 2 0 1) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 1] []) (.flag .ZF)) #v[57, 1]
    (.letOp (n := 60) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (cmpR32R32Effect (π.pc code 22) 2 0 1) (Reg.operands [.gpr 0, .gpr 1] [])) #v[57, 1]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 7, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 5, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (movR32Imm32Effect (π.pc code 17) 5 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR32Imm32Effect (π.pc code 17) 5 0 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 18) (popR64Effect (π.pc code 18) 1 3) (EffectPart.reads (.reg (.gpr 3)) [.gpr 4] []) (.reg (.gpr 3))) #v[4]
    (.letOp (n := 58) (.out (π.pc code 18) (popR64Effect (π.pc code 18) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 18) (ForAllInputs (DataPopPre (π.pc code 18))) (popR64Effect (π.pc code 18) 1 3) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 60) (.out (π.pc code 19) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[58]
    (.letOp (n := 61) (.out (π.pc code 19) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[58]
    (.letOp (n := 62) (.exec (π.pc code 19) (ForAllInputs (DataRetPre (π.pc code 19))) (retEffect) (Reg.operands [.gpr 4] [])) #v[58]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 57), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (pushR64Effect (π.pc code 13) 1 3) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4, .gpr 3] []) (.reg (.gpr 4))) #v[4, 3]
    (.letOp (n := 56) (.exec (π.pc code 13) (ForAllInputs (DataPushPre (π.pc code 13))) (pushR64Effect (π.pc code 13) 1 3) (Reg.operands [.gpr 4, .gpr 3] [])) #v[4, 3]
    (.letOp (n := 57) (.out (π.pc code 14) (xorR32R32Effect (π.pc code 14) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (xorR32R32Effect (π.pc code 14) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 15) (movR32Imm32Effect (π.pc code 15) 5 3 0xca) (EffectPart.reads (.reg (.gpr 3)) [] []) (.reg (.gpr 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR32Imm32Effect (π.pc code 15) 5 3 0xca) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 5, RegMap.args [(2, 2), (3, 59), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 57), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movR64R64Effect (π.pc code 7) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR64R64Effect (π.pc code 7) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 8) (leaR64Effect (π.pc code 8) 7 (.base 7 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (leaR64Effect (π.pc code 8) 7 (.base 7 (.d32 0x8c))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 9) (cmpxchgMRAtEffect (π.pc code 9) 9 32 8 (.base 2 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8, .gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[8, 0, 55]
    (.letOp (n := 60) (.exec (π.pc code 9) (ForAllInputs (DataLockedRmwPre (π.pc code 9) (fun s => AddrMode.addr (.base 2 (.d32 0x8c)) s ((π.pc code 9) + BitVec.ofNat 64 9)) 4)) (cmpxchgMRAtEffect (π.pc code 9) 9 32 8 (.base 2 (.d32 0x8c))) (Reg.operands [.gpr 8, .gpr 0, .gpr 2] [])) #v[8, 0, 55]
    (.letOp (n := 61) (.out (π.pc code 10) (orR32Imm32Effect (π.pc code 10) 7 8 0x40000000) (EffectPart.reads (.reg (.gpr 8)) [.gpr 8] []) (.reg (.gpr 8))) #v[8]
    (.letOp (n := 62) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (orR32Imm32Effect (π.pc code 10) 7 8 0x40000000) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 63) (.out (π.pc code 11) (testR32R32Effect (π.pc code 11) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[59, 59]
    (.letOp (n := 64) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (testR32R32Effect (π.pc code 11) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[59, 59]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 13, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 2, RegMap.args [(0, 59), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 57), (8, 61), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32M32LowEffect (π.pc code 0) 1 (.base 7 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.base 7 (.d32 0x8c)) s ((π.pc code 0) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 0) 1 (.base 7 (.d32 0x8c))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64SegM64Effect (π.pc code 1) 9 .fs 0 (.abs none 0 0x0)) (EffectPart.reads (.reg (.gpr 0)) [.fsBase] []) (.reg (.gpr 0))) #v[53]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataLoadPre (π.pc code 1) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 1) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 1) 9 .fs 0 (.abs none 0 0x0)) (Reg.operands [.fsBase] [])) #v[53]
    (.letOp (n := 59) (.out (π.pc code 2) (movR32M32Effect (π.pc code 2) 8 (.base 0 (.d8 0x30))) (EffectPart.reads (.reg (.gpr 8)) [.gpr 0] []) (.reg (.gpr 8))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataLoadPre (π.pc code 2) (fun s => AddrMode.addr (.base 0 (.d8 0x30)) s ((π.pc code 2) + BitVec.ofNat 64 4)) 4)) (movR32M32Effect (π.pc code 2) 8 (.base 0 (.d8 0x30))) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 3) (andR32Imm32Effect (π.pc code 3) 6 1 0xbfffffff) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (andR32Imm32Effect (π.pc code 3) 6 1 0xbfffffff) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 63) (.out (π.pc code 4) (xorR32R32Effect (π.pc code 4) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (xorR32R32Effect (π.pc code 4) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (cmpR32R32Effect (π.pc code 5) 3 1 8) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 8] []) (.flag .ZF)) #v[61, 59]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (cmpR32R32Effect (π.pc code 5) 3 1 8) (Reg.operands [.gpr 1, .gpr 8] [])) #v[61, 59]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 14, RegMap.args [(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 1, RegMap.args [(0, 63), (1, 61), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 59), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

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

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__lockfile", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40edb7 : Nat := 0
noncomputable abbrev block_0x40edd7 : Nat := 1
noncomputable abbrev block_0x40edf5 : Nat := 2
noncomputable abbrev block_0x40ee00 : Nat := 3
noncomputable abbrev block_0x40ee07 : Nat := 4
noncomputable abbrev block_0x40ee11 : Nat := 5
noncomputable abbrev block_0x40ee1f : Nat := 6
noncomputable abbrev block_0x40ee2f : Nat := 7
noncomputable abbrev block_0x40ee3d : Nat := 8
noncomputable abbrev block_0x40ee3f : Nat := 9
noncomputable abbrev block_0x40ee45 : Nat := 10
noncomputable abbrev block_0x40ee4d : Nat := 11
noncomputable abbrev block_0x40ee4f : Nat := 12
noncomputable abbrev block_0x40ee51 : Nat := 13
noncomputable abbrev block_0x40ee56 : Nat := 14

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 15 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 15 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__lockfile
