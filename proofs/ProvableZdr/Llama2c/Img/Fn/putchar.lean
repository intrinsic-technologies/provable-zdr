/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Instructions.MovSeg.Triple
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Seg
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.putchar

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x8B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x78, 0x1A, 0x74, 0x13, 0x25, 0xFF, 0xFF, 0xFF,
    0xBF, 0x64, 0x48, 0x8B, 0x14, 0x25, 0x00, 0x00, 0x00, 0x00, 0x3B, 0x42, 0x30, 0x74, 0x05, 0xE9,
    0x00, 0x00, 0x00, 0x00, 0x40, 0x0F, 0xB6, 0xC7, 0x3B, 0x05, 0x00, 0x00, 0x00, 0x00, 0x74, 0x1F,
    0x48, 0x8B, 0x15, 0x00, 0x00, 0x00, 0x00, 0x48, 0x3B, 0x15, 0x00, 0x00, 0x00, 0x00, 0x74, 0x0F,
    0x48, 0x8D, 0x4A, 0x01, 0x48, 0x89, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x40, 0x88, 0x3A, 0xC3, 0x89,
    0xC6, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 6), (0x6, 2), (0x8, 2), (0xa, 2), (0xc, 5), (0x11, 9), (0x1a, 3), (0x1d, 2),
    (0x1f, 5), (0x24, 4), (0x28, 6), (0x2e, 2), (0x30, 7), (0x37, 7), (0x3e, 2), (0x40, 4),
    (0x44, 7), (0x4b, 3), (0x4e, 1), (0x4f, 2), (0x51, 7), (0x58, 5)]
  relocs := [⟨0x2, .pc32, "__stdout_FILE", 136⟩, ⟨0x20, .plt32, "locking_putc.constprop.0", (-4)⟩,
    ⟨0x2a, .pc32, "__stdout_FILE", 140⟩, ⟨0x33, .pc32, "__stdout_FILE", 36⟩,
    ⟨0x3a, .pc32, "__stdout_FILE", 28⟩, ⟨0x47, .pc32, "__stdout_FILE", 36⟩,
    ⟨0x54, .pc32, "__stdout_FILE", (-4)⟩, ⟨0x59, .plt32, "__overflow", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x6 (.node 0xa (.node 0x1d (.node 0x40 .nil .nil) .nil) (.node 0x2e
    (.node 0x4f .nil .nil) .nil)) (.node 0x11 (.node 0x24 (.node 0x4b .nil .nil) .nil) (.node 0x37
    (.node 0x58 .nil .nil) .nil))) (.node 0x8 (.node 0xc (.node 0x1f (.node 0x44 .nil .nil) .nil)
    (.node 0x30 (.node 0x51 .nil .nil) .nil)) (.node 0x1a (.node 0x28 (.node 0x4e .nil .nil) .nil)
    (.node 0x3e .nil .nil))))
  firsts := (.node 0x0 (.node 0x3 (.node 0x8 (.node 0x13 .nil .nil) .nil) (.node 0xc .nil .nil))
    (.node 0x4 (.node 0x9 .nil .nil) (.node 0xf .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 3, 1] (.node [1] (.node [0] (.node [2, 2, 0] .nil .nil) .nil)
    (.node [2, 2, 1] .nil .nil)) (.node [2, 2, 2, 1] (.node [2, 2, 1] .nil .nil)
    (.node [2, 1, 1, 3] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffe (.node 0x6dff81ffc8ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff3f .nil .nil) .nil) (.node 0x6dff81ffc0fffb .nil .nil))
    (.node 0x6dff81ffc0fffb (.node 0x6dff81ffc0fffe .nil .nil) (.node 0x6dff81ffc0fffd .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (movR32R32Effect (π.pc code 19) 2 6 0) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0] []) (.reg (.gpr 6))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (movR32R32Effect (π.pc code 19) 2 6 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 20) (leaR64Effect (π.pc code 20) 7 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (leaR64Effect (π.pc code 20) 7 (.rip (π.rel32 code 6))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.fn "__overflow", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 55), (7, 57), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (leaR64Effect (π.pc code 15) 1 (.base 2 (.d8 0x1))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (leaR64Effect (π.pc code 15) 1 (.base 2 (.d8 0x1))) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.exec (π.pc code 16) (ForAllInputs (DataStorePre (π.pc code 16) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 16) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 16) 1 (.rip (π.rel32 code 5))) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.base 2 .none) s ((π.pc code 17) + BitVec.ofNat 64 3)) 1)) (movM8R8Effect (π.pc code 17) 3 7 (.base 2 .none)) (Reg.operands [.gpr 7, .gpr 2] [])) #v[7, 2]
    (.letOp (n := 59) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 60) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 61) (.exec (π.pc code 18) (ForAllInputs (DataRetPre (π.pc code 18))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 55), (2, 2), (3, 3), (4, 60), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62) (some ⟨59, by decide⟩)))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 12) (movR64M64Effect (π.pc code 12) 2 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 12) (ForAllInputs (DataLoadPre (π.pc code 12) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 12) + BitVec.ofNat 64 7)) 8)) (movR64M64Effect (π.pc code 12) 2 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 13) (cmpR64M64Effect (π.pc code 13) 2 (.rip (π.rel32 code 4))) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 13) + BitVec.ofNat 64 7)) 8)) (cmpR64M64Effect (π.pc code 13) 2 (.rip (π.rel32 code 4))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movzxR32R8Effect (π.pc code 9) 4 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movzxR32R8Effect (π.pc code 9) 4 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 10) (cmpR32M32Effect (π.pc code 10) 6 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 10) (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 10) + BitVec.ofNat 64 6)) 4)) (cmpR32M32Effect (π.pc code 10) 6 0 (.rip (π.rel32 code 2))) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.pure (condOp 4)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b3 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.fn "locking_putc.constprop.0", RegMap.args (entryMap (live 3)) 55⟩)

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (andEaxImm32Effect (π.pc code 4) 0xbfffffff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (andEaxImm32Effect (π.pc code 4) 0xbfffffff) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 5) (movR64SegM64Effect (π.pc code 5) 9 .fs 2 (.abs none 0 0x0)) (EffectPart.reads (.reg (.gpr 2)) [.fsBase] []) (.reg (.gpr 2))) #v[53]
    (.letOp (n := 58) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => segBase (SegReg.read .fs s) + AddrMode.addr (.abs none 0 0x0) s ((π.pc code 5) + BitVec.ofNat 64 9)) 8)) (movR64SegM64Effect (π.pc code 5) 9 .fs 2 (.abs none 0 0x0)) (Reg.operands [.fsBase] [])) #v[53]
    (.letOp (n := 59) (.out (π.pc code 6) (cmpR32M32Effect (π.pc code 6) 3 0 (.base 2 (.d8 0x30))) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 2] []) (.flag .ZF)) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 6) (ForAllInputs (DataLoadPre (π.pc code 6) (fun s => AddrMode.addr (.base 2 (.d8 0x30)) s ((π.pc code 6) + BitVec.ofNat 64 3)) 4)) (cmpR32M32Effect (π.pc code 6) 3 0 (.base 2 (.d8 0x30))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[55, 57]
    (.letOp (n := 61) (.pure (condOp 4)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b1 (_π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.pure (condOp 4)) #v[19]
    (.terminate (.condBr (Fin.last 55) ⟨.local 3, RegMap.args (entryMap (live 1)) 56⟩ ⟨.local 2, RegMap.args (entryMap (live 1)) 56⟩))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32M32LowEffect (π.pc code 0) 0 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 0) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 0) 0 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1) (testR32R32Effect (π.pc code 1) 2 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[55, 55]
    (.letOp (n := 58) (.out (π.pc code 1) (testR32R32Effect (π.pc code 1) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[55, 55]
    (.letOp (n := 59) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (testR32R32Effect (π.pc code 1) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[55, 55]
    (.letOp (n := 60) (.pure (condOp 8)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 4, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (20, 58), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"putchar", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x408ed4 : Nat := 0
noncomputable abbrev block_0x408ede : Nat := 1
noncomputable abbrev block_0x408ee0 : Nat := 2
noncomputable abbrev block_0x408ef3 : Nat := 3
noncomputable abbrev block_0x408ef8 : Nat := 4
noncomputable abbrev block_0x408f04 : Nat := 5
noncomputable abbrev block_0x408f14 : Nat := 6
noncomputable abbrev block_0x408f23 : Nat := 7

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 8 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 8 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.putchar
