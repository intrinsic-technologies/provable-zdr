/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comisd
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Ucomisd
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.floor

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x66, 0x48, 0x0F, 0x7E, 0xC1, 0x48, 0x89, 0xC8, 0x48, 0xC1, 0xE8, 0x34, 0x25, 0xFF, 0x07, 0x00,
    0x00, 0x3D, 0x32, 0x04, 0x00, 0x00, 0x40, 0x0F, 0x9F, 0xC6, 0x7F, 0x44, 0x66, 0x0F, 0xEF, 0xC9,
    0x66, 0x0F, 0x2E, 0xC1, 0x0F, 0x9B, 0xC2, 0x0F, 0x45, 0xD6, 0x84, 0xD2, 0x75, 0x32, 0xF2, 0x0F,
    0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x28, 0xC8, 0x48, 0x85, 0xC9, 0x78, 0x22, 0xF2,
    0x0F, 0x58, 0xCA, 0xF2, 0x0F, 0x5C, 0xCA, 0xF2, 0x0F, 0x5C, 0xC8, 0x3D, 0xFE, 0x03, 0x00, 0x00,
    0x7E, 0x31, 0x66, 0x0F, 0xEF, 0xD2, 0xF2, 0x0F, 0x58, 0xC1, 0x66, 0x0F, 0x2F, 0xCA, 0x77, 0x2E,
    0xC3, 0xF2, 0x0F, 0x5C, 0xCA, 0xF2, 0x0F, 0x58, 0xCA, 0xF2, 0x0F, 0x5C, 0xC8, 0x3D, 0xFE, 0x03,
    0x00, 0x00, 0x7F, 0xDE, 0xF2, 0x0F, 0x10, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x11, 0x4C,
    0x24, 0xF8, 0xC3, 0xF2, 0x0F, 0x11, 0x4C, 0x24, 0xF8, 0x66, 0x0F, 0xEF, 0xC0, 0xC3, 0xF2, 0x0F,
    0x5C, 0x05, 0x00, 0x00, 0x00, 0x00, 0xC3]
  instrs := [(0x0, 5), (0x5, 3), (0x8, 4), (0xc, 5), (0x11, 5), (0x16, 4), (0x1a, 2), (0x1c, 4),
    (0x20, 4), (0x24, 3), (0x27, 3), (0x2a, 2), (0x2c, 2), (0x2e, 8), (0x36, 4), (0x3a, 3),
    (0x3d, 2), (0x3f, 4), (0x43, 4), (0x47, 4), (0x4b, 5), (0x50, 2), (0x52, 4), (0x56, 4),
    (0x5a, 4), (0x5e, 2), (0x60, 1), (0x61, 4), (0x65, 4), (0x69, 4), (0x6d, 5), (0x72, 2),
    (0x74, 8), (0x7c, 6), (0x82, 1), (0x83, 6), (0x89, 4), (0x8d, 1), (0x8e, 8), (0x96, 1)]
  relocs := [⟨0x32, .pc32, ".rodata", 2228⟩, ⟨0x78, .pc32, ".rodata", 2220⟩,
    ⟨0x92, .pc32, ".rodata", 1972⟩]
  links := []
  offsets := (.node 0x0 (.node 0x5 (.node 0xc (.node 0x1c (.node 0x3a (.node 0x72 .nil .nil) .nil)
    (.node 0x56 (.node 0x96 .nil .nil) .nil)) (.node 0x2a (.node 0x47 (.node 0x83 .nil .nil) .nil)
    (.node 0x61 .nil .nil))) (.node 0x16 (.node 0x24 (.node 0x3f (.node 0x7c .nil .nil) .nil)
    (.node 0x5e .nil .nil)) (.node 0x2e (.node 0x50 (.node 0x8d .nil .nil) .nil)
    (.node 0x69 .nil .nil)))) (.node 0x8 (.node 0x11 (.node 0x20 (.node 0x3d
    (.node 0x74 .nil .nil) .nil) (.node 0x5a .nil .nil)) (.node 0x2c (.node 0x4b
    (.node 0x89 .nil .nil) .nil) (.node 0x65 .nil .nil))) (.node 0x1a (.node 0x27 (.node 0x43
    (.node 0x82 .nil .nil) .nil) (.node 0x60 .nil .nil)) (.node 0x36 (.node 0x52
    (.node 0x8e .nil .nil) .nil) (.node 0x6d .nil .nil)))))
  firsts := (.node 0x0 (.node 0x7 (.node 0x11 (.node 0x20 .nil .nil) .nil) (.node 0x1a
    (.node 0x26 .nil .nil) .nil)) (.node 0xd (.node 0x16 (.node 0x23 .nil .nil) .nil)
    (.node 0x1b .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0fbff, 0x6dff81ffc0fbff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 4, 2, 1] (.node [2, 4, 2, 2, 2, 1] (.node [3, 3, 3, 4, 1]
    (.node [2, 1, 3] .nil .nil) .nil) (.node [3] (.node [3, 3] .nil .nil) .nil))
    (.node [2, 2, 2, 1] (.node [2, 3, 4, 1] (.node [1, 2, 3] .nil .nil) .nil)
    (.node [3, 3, 3, 4, 1] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fbfc (.node 0x6dff81ffc0fbff (.node 0x6dff81ffc0fbff
    (.node 0x6dff81ff40fbff .nil .nil) .nil) (.node 0x6dff81ffc0fbff
    (.node 0x6dff81ffc0fbff .nil .nil) .nil)) (.node 0x6dff81fcc0fbff (.node 0x6dff81ffc0fbff
    (.node 0x6dff81ffc0fbff .nil .nil) .nil) (.node 0x6dff81ffc0fbff .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 38) (subsdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 38) (subsdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 39]
    (.letOp (n := 57) (.exec (π.pc code 38) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 38) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 38) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (π.pc code 38) 8 0 (.rip (π.rel32 code 2))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.letOp (n := 58) (.out (π.pc code 39) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 39) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 39) (ForAllInputs (DataRetPre (π.pc code 39))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 35) (ForAllInputs (DataStorePre (π.pc code 35) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf8)) s ((π.pc code 35) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 35) 6 1 (.sib 4 none 0 (.d8 0xf8))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[24, 4]
    (.letOp (n := 56) (.out (π.pc code 36) (pxorXmmXmmEffect (π.pc code 36) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 57) (.exec (π.pc code 36) (fun s => s.RIP = (π.pc code 36)) (pxorXmmXmmEffect (π.pc code 36) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 58) (.out (π.pc code 37) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 37) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 37) (ForAllInputs (DataRetPre (π.pc code 37))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 32) (movsdXmmM64Effect (π.pc code 32) 8 0 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 32) (ForAllInputs (DataLoadPre (π.pc code 32) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 32) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 32) 8 0 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 33) (ForAllInputs (DataStorePre (π.pc code 33) (fun s => AddrMode.addr (.sib 4 none 0 (.d8 0xf8)) s ((π.pc code 33) + BitVec.ofNat 64 6)) 8)) (movsdM64XmmEffect (π.pc code 33) 6 1 (.sib 4 none 0 (.d8 0xf8))) (Reg.operands [.xmm 1, .gpr 4] [])) #v[24, 4]
    (.letOp (n := 58) (.out (π.pc code 34) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 34) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 34) (ForAllInputs (DataRetPre (π.pc code 34))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (subsdXmmXmmEffect (π.pc code 27) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[24, 25, 39]
    (.letOp (n := 56) (.out (π.pc code 27) (subsdXmmXmmEffect (π.pc code 27) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[24, 25, 39]
    (.letOp (n := 57) (.exec (π.pc code 27) (FpMasked (fun s => s.RIP = (π.pc code 27))) (subsdXmmXmmEffect (π.pc code 27) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[24, 25, 39]
    (.letOp (n := 58) (.out (π.pc code 28) (addsdXmmXmmEffect (π.pc code 28) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[56, 25, 55]
    (.letOp (n := 59) (.out (π.pc code 28) (addsdXmmXmmEffect (π.pc code 28) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[56, 25, 55]
    (.letOp (n := 60) (.exec (π.pc code 28) (FpMasked (fun s => s.RIP = (π.pc code 28))) (addsdXmmXmmEffect (π.pc code 28) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[56, 25, 55]
    (.letOp (n := 61) (.out (π.pc code 29) (subsdXmmXmmEffect (π.pc code 29) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[59, 23, 58]
    (.letOp (n := 62) (.out (π.pc code 29) (subsdXmmXmmEffect (π.pc code 29) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[59, 23, 58]
    (.letOp (n := 63) (.exec (π.pc code 29) (FpMasked (fun s => s.RIP = (π.pc code 29))) (subsdXmmXmmEffect (π.pc code 29) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[59, 23, 58]
    (.letOp (n := 64) (.out (π.pc code 30) (cmpEaxImm32Effect (π.pc code 30) 0x3fe) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 65) (.out (π.pc code 30) (cmpEaxImm32Effect (π.pc code 30) 0x3fe) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[0]
    (.letOp (n := 66) (.out (π.pc code 30) (cmpEaxImm32Effect (π.pc code 30) 0x3fe) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[0]
    (.letOp (n := 67) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (cmpEaxImm32Effect (π.pc code 30) 0x3fe) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 68) (.pure (condOp 15)) #v[64, 65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 26) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 26) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 26) (ForAllInputs (DataRetPre (π.pc code 26))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 22) (pxorXmmXmmEffect (π.pc code 22) 4 2 2) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 2] []) (.reg (.xmm 2))) #v[25, 25]
    (.letOp (n := 56) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (pxorXmmXmmEffect (π.pc code 22) 4 2 2) (Reg.operands [.xmm 2, .xmm 2] [])) #v[25, 25]
    (.letOp (n := 57) (.out (π.pc code 23) (addsdXmmXmmEffect (π.pc code 23) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 23) (addsdXmmXmmEffect (π.pc code 23) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 24, 39]
    (.letOp (n := 59) (.exec (π.pc code 23) (FpMasked (fun s => s.RIP = (π.pc code 23))) (addsdXmmXmmEffect (π.pc code 23) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 24) (comisdXmmXmmEffect (π.pc code 24) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[24, 55, 57]
    (.letOp (n := 61) (.out (π.pc code 24) (comisdXmmXmmEffect (π.pc code 24) 4 1 2) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 2, .mxcsr] []) (.flag .CF)) #v[24, 55, 57]
    (.letOp (n := 62) (.out (π.pc code 24) (comisdXmmXmmEffect (π.pc code 24) 4 1 2) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 2, .mxcsr] []) (.flag .ZF)) #v[24, 55, 57]
    (.letOp (n := 63) (.exec (π.pc code 24) (FpMasked (fun s => s.RIP = (π.pc code 24))) (comisdXmmXmmEffect (π.pc code 24) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[24, 55, 57]
    (.letOp (n := 64) (.pure (condOp 7)) #v[61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 58), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 61), (19, 62), (22, 22), (23, 58), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 60), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (addsdXmmXmmEffect (π.pc code 17) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[24, 25, 39]
    (.letOp (n := 56) (.out (π.pc code 17) (addsdXmmXmmEffect (π.pc code 17) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[24, 25, 39]
    (.letOp (n := 57) (.exec (π.pc code 17) (FpMasked (fun s => s.RIP = (π.pc code 17))) (addsdXmmXmmEffect (π.pc code 17) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[24, 25, 39]
    (.letOp (n := 58) (.out (π.pc code 18) (subsdXmmXmmEffect (π.pc code 18) 4 1 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[56, 25, 55]
    (.letOp (n := 59) (.out (π.pc code 18) (subsdXmmXmmEffect (π.pc code 18) 4 1 2) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 2, .mxcsr] []) (.reg (.xmm 1))) #v[56, 25, 55]
    (.letOp (n := 60) (.exec (π.pc code 18) (FpMasked (fun s => s.RIP = (π.pc code 18))) (subsdXmmXmmEffect (π.pc code 18) 4 1 2) (Reg.operands [.xmm 1, .xmm 2, .mxcsr] [])) #v[56, 25, 55]
    (.letOp (n := 61) (.out (π.pc code 19) (subsdXmmXmmEffect (π.pc code 19) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[59, 23, 58]
    (.letOp (n := 62) (.out (π.pc code 19) (subsdXmmXmmEffect (π.pc code 19) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[59, 23, 58]
    (.letOp (n := 63) (.exec (π.pc code 19) (FpMasked (fun s => s.RIP = (π.pc code 19))) (subsdXmmXmmEffect (π.pc code 19) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[59, 23, 58]
    (.letOp (n := 64) (.out (π.pc code 20) (cmpEaxImm32Effect (π.pc code 20) 0x3fe) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 65) (.out (π.pc code 20) (cmpEaxImm32Effect (π.pc code 20) 0x3fe) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[0]
    (.letOp (n := 66) (.out (π.pc code 20) (cmpEaxImm32Effect (π.pc code 20) 0x3fe) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[0]
    (.letOp (n := 67) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (cmpEaxImm32Effect (π.pc code 20) 0x3fe) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 68) (.pure (condOp 14)) #v[64, 65, 66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (20, 65), (21, 66), (22, 22), (23, 23), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movsdXmmM64Effect (π.pc code 13) 8 2 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 13) (ForAllInputs (DataLoadPre (π.pc code 13) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 13) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 13) 8 2 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 14) (movapdXmmXmmEffect (π.pc code 14) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 58) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movapdXmmXmmEffect (π.pc code 14) 4 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 59) (.out (π.pc code 15) (testR64R64Effect (π.pc code 15) 1 1) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 1] []) (.flag .SF)) #v[1, 1]
    (.letOp (n := 60) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (testR64R64Effect (π.pc code 15) 1 1) (Reg.operands [.gpr 1, .gpr 1] [])) #v[1, 1]
    (.letOp (n := 61) (.pure (condOp 8)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 59), (22, 22), (23, 23), (24, 57), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (pxorXmmXmmEffect (π.pc code 7) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 56) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (pxorXmmXmmEffect (π.pc code 7) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 57) (.out (π.pc code 8) (ucomisdXmmXmmEffect (π.pc code 8) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 55, 39]
    (.letOp (n := 58) (.out (π.pc code 8) (ucomisdXmmXmmEffect (π.pc code 8) 4 0 1) (EffectPart.reads (.flag .PF) [.xmm 0, .xmm 1, .mxcsr] []) (.flag .PF)) #v[23, 55, 39]
    (.letOp (n := 59) (.out (π.pc code 8) (ucomisdXmmXmmEffect (π.pc code 8) 4 0 1) (EffectPart.reads (.flag .ZF) [.xmm 0, .xmm 1, .mxcsr] []) (.flag .ZF)) #v[23, 55, 39]
    (.letOp (n := 60) (.exec (π.pc code 8) (FpMasked (fun s => s.RIP = (π.pc code 8))) (ucomisdXmmXmmEffect (π.pc code 8) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 55, 39]
    (.letOp (n := 61) (.out (π.pc code 9) (atFlags (condHolds 11) (setccR8Effect (π.pc code 9) 3 2)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.PF]) (.reg (.gpr 2))) #v[2, 58]
    (.letOp (n := 62) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (atFlags (condHolds 11) (setccR8Effect (π.pc code 9) 3 2)) (Reg.operands [.gpr 2, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.PF])) #v[2, 58]
    (.letOp (n := 63) (.out (π.pc code 10) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 10) 3 2 6)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF]) (.reg (.gpr 2))) #v[61, 6, 59]
    (.letOp (n := 64) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (atFlags (condHolds 5) (cmovR32R32Effect (π.pc code 10) 3 2 6)) (Reg.operands [.gpr 2, .gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF])) #v[61, 6, 59]
    (.letOp (n := 65) (.out (π.pc code 11) (testR8R8Effect (π.pc code 11) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[63, 63]
    (.letOp (n := 66) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (testR8R8Effect (π.pc code 11) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[63, 63]
    (.letOp (n := 67) (.pure (condOp 5)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 55), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movqR64XmmEffect (π.pc code 0) 5 1 0) (EffectPart.reads (.reg (.gpr 1)) [.xmm 0] []) (.reg (.gpr 1))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movqR64XmmEffect (π.pc code 0) 5 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 0 1) (Reg.operands [.gpr 1] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 2) (shrR64Effect (π.pc code 2) 4 0 52) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[57]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (shrR64Effect (π.pc code 2) 4 0 52) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[57]
    (.letOp (n := 61) (.out (π.pc code 3) (andEaxImm32Effect (π.pc code 3) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (andEaxImm32Effect (π.pc code 3) 0x7ff) (Reg.operands [.gpr 0] [])) #v[59]
    (.letOp (n := 63) (.out (π.pc code 4) (cmpEaxImm32Effect (π.pc code 4) 0x432) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[61]
    (.letOp (n := 64) (.out (π.pc code 4) (cmpEaxImm32Effect (π.pc code 4) 0x432) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[61]
    (.letOp (n := 65) (.out (π.pc code 4) (cmpEaxImm32Effect (π.pc code 4) 0x432) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[61]
    (.letOp (n := 66) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (cmpEaxImm32Effect (π.pc code 4) 0x432) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 67) (.out (π.pc code 5) (atFlags (condHolds 15) (setccR8Effect (π.pc code 5) 4 6)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 6))) #v[6, 63, 64, 65]
    (.letOp (n := 68) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (atFlags (condHolds 15) (setccR8Effect (π.pc code 5) 4 6)) (Reg.operands [.gpr 6, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[6, 63, 64, 65]
    (.letOp (n := 69) (.pure (condOp 15)) #v[63, 64, 65]
    (.terminate (.condBr (Fin.last 69) ⟨.local 5, RegMap.args [(0, 61), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 67), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩ ⟨.local 1, RegMap.args [(0, 61), (1, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 67), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (20, 64), (21, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"floor", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4117e6 : Nat := 0
noncomputable abbrev block_0x411802 : Nat := 1
noncomputable abbrev block_0x411814 : Nat := 2
noncomputable abbrev block_0x411825 : Nat := 3
noncomputable abbrev block_0x411838 : Nat := 4
noncomputable abbrev block_0x411846 : Nat := 5
noncomputable abbrev block_0x411847 : Nat := 6
noncomputable abbrev block_0x41185a : Nat := 7
noncomputable abbrev block_0x411869 : Nat := 8
noncomputable abbrev block_0x411874 : Nat := 9

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 10 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 10 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.floor
