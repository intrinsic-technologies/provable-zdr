/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movaps
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Mulss
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Subss
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xorps
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.roundf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x66, 0x0F, 0x7E, 0xC0, 0x89, 0xC2, 0xC1, 0xEA, 0x17, 0x0F, 0xB6, 0xCA, 0x80, 0xFA, 0x95, 0x77,
    0x3F, 0x0F, 0x28, 0xC8, 0x85, 0xC0, 0x78, 0x39, 0xF3, 0x0F, 0x10, 0x1D, 0x00, 0x00, 0x00, 0x00,
    0x0F, 0x28, 0xD1, 0xF3, 0x0F, 0x58, 0xD3, 0x83, 0xF9, 0x7D, 0x76, 0x2E, 0xF3, 0x0F, 0x5C, 0xD3,
    0xF3, 0x0F, 0x5C, 0xD1, 0x0F, 0x2F, 0x15, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x58, 0xCA, 0x0F,
    0x28, 0xC1, 0x76, 0x25, 0xF3, 0x0F, 0x5C, 0x05, 0x00, 0x00, 0x00, 0x00, 0x85, 0xC0, 0x78, 0x30,
    0xC3, 0x0F, 0x57, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xBE, 0x66, 0x0F, 0xEF, 0xC9, 0xF3, 0x0F,
    0x11, 0x54, 0x24, 0xFC, 0xF3, 0x0F, 0x59, 0xC1, 0xC3, 0xF3, 0x0F, 0x10, 0x0D, 0x00, 0x00, 0x00,
    0x00, 0x0F, 0x2F, 0xCA, 0x72, 0xD6, 0xF3, 0x0F, 0x58, 0x05, 0x00, 0x00, 0x00, 0x00, 0xEB, 0xCC,
    0x0F, 0x57, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC3]
  instrs := [(0x0, 4), (0x4, 2), (0x6, 3), (0x9, 3), (0xc, 3), (0xf, 2), (0x11, 3), (0x14, 2),
    (0x16, 2), (0x18, 8), (0x20, 3), (0x23, 4), (0x27, 3), (0x2a, 2), (0x2c, 4), (0x30, 4),
    (0x34, 7), (0x3b, 4), (0x3f, 3), (0x42, 2), (0x44, 8), (0x4c, 2), (0x4e, 2), (0x50, 1),
    (0x51, 7), (0x58, 2), (0x5a, 4), (0x5e, 6), (0x64, 4), (0x68, 1), (0x69, 8), (0x71, 3),
    (0x74, 2), (0x76, 8), (0x7e, 2), (0x80, 7), (0x87, 1)]
  relocs := [⟨0x1c, .pc32, ".rodata", 1884⟩, ⟨0x37, .pc32, ".rodata", 1888⟩,
    ⟨0x48, .pc32, ".rodata", 1880⟩, ⟨0x54, .pc32, ".rodata", 1180⟩, ⟨0x6d, .pc32, ".rodata", 1892⟩,
    ⟨0x7a, .pc32, ".rodata", 1880⟩, ⟨0x83, .pc32, ".rodata", 1180⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0x9 (.node 0x14 (.node 0x30 (.node 0x71 .nil .nil) .nil)
    (.node 0x50 .nil .nil)) (.node 0x23 (.node 0x42 (.node 0x80 .nil .nil) .nil)
    (.node 0x5e .nil .nil))) (.node 0xf (.node 0x18 (.node 0x3b (.node 0x76 .nil .nil) .nil)
    (.node 0x58 .nil .nil)) (.node 0x2a (.node 0x4c .nil .nil) (.node 0x68 .nil .nil))))
    (.node 0x6 (.node 0xc (.node 0x16 (.node 0x34 (.node 0x74 .nil .nil) .nil)
    (.node 0x51 .nil .nil)) (.node 0x27 (.node 0x44 (.node 0x87 .nil .nil) .nil)
    (.node 0x64 .nil .nil))) (.node 0x11 (.node 0x20 (.node 0x3f (.node 0x7e .nil .nil) .nil)
    (.node 0x5a .nil .nil)) (.node 0x2c (.node 0x4e .nil .nil) (.node 0x69 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x6 (.node 0xe (.node 0x18 .nil .nil) (.node 0x23 .nil .nil))
    (.node 0x15 (.node 0x1e .nil .nil) .nil)) (.node 0x9 (.node 0x14 (.node 0x1a .nil .nil) .nil)
    (.node 0x17 (.node 0x21 .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 3, 1] (.node [2, 2, 1] (.node [3, 3, 4, 3, 2, 1] (.node [2, 0] .nil .nil)
    (.node [2, 3] .nil .nil)) (.node [2, 1] (.node [2, 3, 1] .nil .nil) .nil))
    (.node [2, 2, 3, 3, 1] (.node [3] (.node [2, 1, 3, 3] .nil .nil) .nil) (.node [3]
    (.node [3, 0] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fff8 (.node 0x6dff81f8c0ffff (.node 0x6dff81ff40ffff
    (.node 0x6dff81f9c0ffff .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81fec0ffff .nil .nil) .nil)) (.node 0x6dff81f9c0ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b11 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (xorpsXmmM128Effect (π.pc code 35) 7 0 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0] []) (.reg (.xmm 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 35) (ForAllInputs (DataAlignedLoadPre (π.pc code 35) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 35) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 35) 7 0 (.rip (π.rel32 code 6))) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 36) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 36) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 36) (ForAllInputs (DataRetPre (π.pc code 36))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (addssXmmM32Effect (π.pc code 33) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 33) (addssXmmM32Effect (π.pc code 33) 8 0 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 39]
    (.letOp (n := 57) (.exec (π.pc code 33) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 33) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 33) + BitVec.ofNat 64 8)) 4))) (addssXmmM32Effect (π.pc code 33) 8 0 (.rip (π.rel32 code 5))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 30) (movssXmmM32Effect (π.pc code 30) 8 1 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 30) (ForAllInputs (DataLoadPre (π.pc code 30) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 30) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 30) 8 1 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 31) (comissXmmXmmEffect (π.pc code 31) 3 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[55, 25, 39]
    (.letOp (n := 58) (.out (π.pc code 31) (comissXmmXmmEffect (π.pc code 31) 3 1 2) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 2, .mxcsr] []) (.flag .CF)) #v[55, 25, 39]
    (.letOp (n := 59) (.exec (π.pc code 31) (FpMasked (fun s => s.RIP = (π.pc code 31))) (comissXmmXmmEffect (π.pc code 31) 3 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[55, 25, 39]
    (.letOp (n := 60) (.pure (condOp 2)) #v[58]
    (.terminate (.condBr (Fin.last 60) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩ ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (pxorXmmXmmEffect (π.pc code 26) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 26) (fun s => s.RIP = (π.pc code 26)) (pxorXmmXmmEffect (π.pc code 26) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.exec (π.pc code 27) (ForAllInputs (DataStorePre (π.pc code 27) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xfc)) s ((π.pc code 27) + BitVec.ofNat 64 6)) 4)) (movssM32XmmEffect (π.pc code 27) 6 2 (.sib 4 none 0 (.d8 0xfc))) (Reg.operands [.xmm 2, .gpr 4] [])) #v[25, 4]
    (.letOp (n := 58) (.out (π.pc code 28) (mulssXmmXmmEffect (π.pc code 28) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 55, 39]
    (.letOp (n := 59) (.out (π.pc code 28) (mulssXmmXmmEffect (π.pc code 28) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 55, 39]
    (.letOp (n := 60) (.exec (π.pc code 28) (FpMasked (fun s => s.RIP = (π.pc code 28))) (mulssXmmXmmEffect (π.pc code 28) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 55, 39]
    (.letOp (n := 61) (.out (π.pc code 29) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 62) (.out (π.pc code 29) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 63) (.exec (π.pc code 29) (ForAllInputs (DataRetPre (π.pc code 29))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 62), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 59), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 58), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 64) (some ⟨61, by decide⟩)))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 24) (xorpsXmmM128Effect (π.pc code 24) 7 1 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1] []) (.reg (.xmm 1))) #v[24]
    (.letOp (n := 56) (.exec (π.pc code 24) (ForAllInputs (DataAlignedLoadPre (π.pc code 24) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 24) + BitVec.ofNat 64 7)) 16 16)) (xorpsXmmM128Effect (π.pc code 24) 7 1 (.rip (π.rel32 code 3))) (Reg.operands [.xmm 1] [])) #v[24]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 23) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 23) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 23) (ForAllInputs (DataRetPre (π.pc code 23))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (testR32R32Effect (π.pc code 21) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (testR32R32Effect (π.pc code 21) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 8)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 11, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (subssXmmM32Effect (π.pc code 20) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 20) (subssXmmM32Effect (π.pc code 20) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 39]
    (.letOp (n := 57) (.exec (π.pc code 20) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 20) + BitVec.ofNat 64 8)) 4))) (subssXmmM32Effect (π.pc code 20) 8 0 (.rip (π.rel32 code 2))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (subssXmmXmmEffect (π.pc code 14) 4 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[25, 26, 39]
    (.letOp (n := 56) (.out (π.pc code 14) (subssXmmXmmEffect (π.pc code 14) 4 2 3) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.xmm 2))) #v[25, 26, 39]
    (.letOp (n := 57) (.exec (π.pc code 14) (FpMasked (fun s => s.RIP = (π.pc code 14))) (subssXmmXmmEffect (π.pc code 14) 4 2 3) (Reg.operands [.xmm 2, .xmm 3, .mxcsr] [])) #v[25, 26, 39]
    (.letOp (n := 58) (.out (π.pc code 15) (subssXmmXmmEffect (π.pc code 15) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[56, 24, 55]
    (.letOp (n := 59) (.out (π.pc code 15) (subssXmmXmmEffect (π.pc code 15) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[56, 24, 55]
    (.letOp (n := 60) (.exec (π.pc code 15) (FpMasked (fun s => s.RIP = (π.pc code 15))) (subssXmmXmmEffect (π.pc code 15) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[56, 24, 55]
    (.letOp (n := 61) (.out (π.pc code 16) (comissXmmM32Effect (π.pc code 16) 7 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[59, 58]
    (.letOp (n := 62) (.out (π.pc code 16) (comissXmmM32Effect (π.pc code 16) 7 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.flag .CF) [.xmm 2, .mxcsr] []) (.flag .CF)) #v[59, 58]
    (.letOp (n := 63) (.out (π.pc code 16) (comissXmmM32Effect (π.pc code 16) 7 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.flag .ZF) [.xmm 2, .mxcsr] []) (.flag .ZF)) #v[59, 58]
    (.letOp (n := 64) (.exec (π.pc code 16) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 16) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 16) + BitVec.ofNat 64 7)) 4))) (comissXmmM32Effect (π.pc code 16) 7 2 (.rip (π.rel32 code 1))) (Reg.operands [.xmm 2, .mxcsr] [])) #v[59, 58]
    (.letOp (n := 65) (.out (π.pc code 17) (addssXmmXmmEffect (π.pc code 17) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[24, 59, 61]
    (.letOp (n := 66) (.out (π.pc code 17) (addssXmmXmmEffect (π.pc code 17) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[24, 59, 61]
    (.letOp (n := 67) (.exec (π.pc code 17) (FpMasked (fun s => s.RIP = (π.pc code 17))) (addssXmmXmmEffect (π.pc code 17) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[24, 59, 61]
    (.letOp (n := 68) (.out (π.pc code 18) (movapsXmmXmmEffect (π.pc code 18) 3 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 1] []) (.reg (.xmm 0))) #v[66]
    (.letOp (n := 69) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movapsXmmXmmEffect (π.pc code 18) 3 0 1) (Reg.operands [.xmm 1] [])) #v[66]
    (.letOp (n := 70) (.pure (condOp 6)) #v[62, 63]
    (.terminate (.condBr (Fin.last 70) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 68), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 68), (24, 66), (25, 59), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 65), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movssXmmM32Effect (π.pc code 9) 8 3 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 3)) [] []) (.reg (.xmm 3))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 9) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 9) 8 3 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 10) (movapsXmmXmmEffect (π.pc code 10) 3 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 1] []) (.reg (.xmm 2))) #v[24]
    (.letOp (n := 58) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movapsXmmXmmEffect (π.pc code 10) 3 2 1) (Reg.operands [.xmm 1] [])) #v[24]
    (.letOp (n := 59) (.out (π.pc code 11) (addssXmmXmmEffect (π.pc code 11) 4 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[57, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 11) (addssXmmXmmEffect (π.pc code 11) 4 2 3) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.xmm 2))) #v[57, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 11) (FpMasked (fun s => s.RIP = (π.pc code 11))) (addssXmmXmmEffect (π.pc code 11) 4 2 3) (Reg.operands [.xmm 2, .xmm 3, .mxcsr] [])) #v[57, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 12) (cmpR32Imm8Effect (π.pc code 12) 3 1 0x7d) (EffectPart.reads (.flag .CF) [.gpr 1] []) (.flag .CF)) #v[1]
    (.letOp (n := 63) (.out (π.pc code 12) (cmpR32Imm8Effect (π.pc code 12) 3 1 0x7d) (EffectPart.reads (.flag .ZF) [.gpr 1] []) (.flag .ZF)) #v[1]
    (.letOp (n := 64) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (cmpR32Imm8Effect (π.pc code 12) 3 1 0x7d) (Reg.operands [.gpr 1] [])) #v[1]
    (.letOp (n := 65) (.pure (condOp 6)) #v[62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 23), (24, 24), (25, 60), (26, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (movapsXmmXmmEffect (π.pc code 6) 3 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movapsXmmXmmEffect (π.pc code 6) 3 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 7) (testR32R32Effect (π.pc code 7) 2 0 0) (EffectPart.reads (.flag .SF) [.gpr 0, .gpr 0] []) (.flag .SF)) #v[0, 0]
    (.letOp (n := 58) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (testR32R32Effect (π.pc code 7) 2 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 59) (.pure (condOp 8)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 57), (22, 22), (23, 23), (24, 55), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movdR32XmmEffect (π.pc code 0) 4 0 0) (EffectPart.reads (.reg (.gpr 0)) [.xmm 0] []) (.reg (.gpr 0))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movdR32XmmEffect (π.pc code 0) 4 0 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32R32Effect (π.pc code 1) 2 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 0] []) (.reg (.gpr 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32R32Effect (π.pc code 1) 2 2 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 2) (shrR32Effect (π.pc code 2) 3 2 23) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 2))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (shrR32Effect (π.pc code 2) 3 2 23) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 3) (movzxR32R8Effect (π.pc code 3) 3 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movzxR32R8Effect (π.pc code 3) 3 1 2) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 4) (cmpR8Imm8Effect (π.pc code 4) 3 2 0x95) (EffectPart.reads (.flag .CF) [.gpr 2] []) (.flag .CF)) #v[59]
    (.letOp (n := 64) (.out (π.pc code 4) (cmpR8Imm8Effect (π.pc code 4) 3 2 0x95) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[59]
    (.letOp (n := 65) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (cmpR8Imm8Effect (π.pc code 4) 3 2 0x95) (Reg.operands [.gpr 2] [])) #v[59]
    (.letOp (n := 66) (.pure (condOp 7)) #v[63, 64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 6, RegMap.args [(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 1, RegMap.args [(0, 55), (1, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 63), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) (.node (b11 π) .nil .nil))
    (.node (b5 π) (.node (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node
    (b8 π) .nil .nil) .nil) (.node (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"roundf", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x407fc8 : Nat := 0
noncomputable abbrev block_0x407fd9 : Nat := 1
noncomputable abbrev block_0x407fe0 : Nat := 2
noncomputable abbrev block_0x407ff4 : Nat := 3
noncomputable abbrev block_0x40800c : Nat := 4
noncomputable abbrev block_0x408014 : Nat := 5
noncomputable abbrev block_0x408018 : Nat := 6
noncomputable abbrev block_0x408019 : Nat := 7
noncomputable abbrev block_0x408022 : Nat := 8
noncomputable abbrev block_0x408031 : Nat := 9
noncomputable abbrev block_0x40803e : Nat := 10
noncomputable abbrev block_0x408048 : Nat := 11

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 12 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 12 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.roundf
