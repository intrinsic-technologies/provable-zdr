/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.Addss
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Cvtsd2ss
import X86Proofs.Lift.Generated.Footprints.Cvtss2sd
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movd
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Shr
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.expf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x66, 0x0F, 0x7E, 0xC2, 0x66, 0x0F, 0xEF, 0xC9, 0x89, 0xD0, 0xF3, 0x0F, 0x5A, 0xC8, 0xC1, 0xE8,
    0x14, 0x25, 0xFF, 0x07, 0x00, 0x00, 0x3D, 0x2A, 0x04, 0x00, 0x00, 0x77, 0x7C, 0xF2, 0x0F, 0x59,
    0x0D, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x15,
    0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0x28, 0xC2, 0xF2, 0x0F, 0x58, 0xC1, 0x66, 0x48, 0x0F, 0x7E,
    0xC0, 0xF2, 0x0F, 0x5C, 0xC2, 0xF2, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xC1,
    0x48, 0xC1, 0xE0, 0x2F, 0x83, 0xE1, 0x1F, 0xF2, 0x0F, 0x5C, 0xC8, 0xF2, 0x0F, 0x10, 0x05, 0x00,
    0x00, 0x00, 0x00, 0x48, 0x03, 0x04, 0xCA, 0x66, 0x48, 0x0F, 0x6E, 0xD8, 0xF2, 0x0F, 0x59, 0xD1,
    0xF2, 0x0F, 0x59, 0xC1, 0xF2, 0x0F, 0x58, 0x15, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x59, 0xC9,
    0xF2, 0x0F, 0x58, 0x05, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x59, 0xC1, 0xF2, 0x0F, 0x58, 0xC2,
    0xF2, 0x0F, 0x59, 0xC3, 0xF2, 0x0F, 0x5A, 0xC0, 0xC3, 0x81, 0xFA, 0x00, 0x00, 0x80, 0xFF, 0x74,
    0x34, 0x3D, 0xF7, 0x07, 0x00, 0x00, 0x77, 0x21, 0x0F, 0x2F, 0x05, 0x00, 0x00, 0x00, 0x00, 0x77,
    0x1D, 0xF3, 0x0F, 0x10, 0x15, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x2F, 0xD0, 0x0F, 0x86, 0x5B, 0xFF,
    0xFF, 0xFF, 0x31, 0xFF, 0xE9, 0x00, 0x00, 0x00, 0x00, 0xF3, 0x0F, 0x58, 0xC0, 0xC3, 0x31, 0xFF,
    0xE9, 0x00, 0x00, 0x00, 0x00, 0x66, 0x0F, 0xEF, 0xC0, 0xC3]
  instrs := [(0x0, 4), (0x4, 4), (0x8, 2), (0xa, 4), (0xe, 3), (0x11, 5), (0x16, 5), (0x1b, 2),
    (0x1d, 8), (0x25, 8), (0x2d, 7), (0x34, 4), (0x38, 4), (0x3c, 5), (0x41, 4), (0x45, 8),
    (0x4d, 3), (0x50, 4), (0x54, 3), (0x57, 4), (0x5b, 8), (0x63, 4), (0x67, 5), (0x6c, 4),
    (0x70, 4), (0x74, 8), (0x7c, 4), (0x80, 8), (0x88, 4), (0x8c, 4), (0x90, 4), (0x94, 4),
    (0x98, 1), (0x99, 6), (0x9f, 2), (0xa1, 5), (0xa6, 2), (0xa8, 7), (0xaf, 2), (0xb1, 8),
    (0xb9, 3), (0xbc, 6), (0xc2, 2), (0xc4, 5), (0xc9, 4), (0xcd, 1), (0xce, 2), (0xd0, 5),
    (0xd5, 4), (0xd9, 1)]
  relocs := [⟨0x21, .pc32, "__exp2f_data", 292⟩, ⟨0x29, .pc32, "__exp2f_data", 284⟩,
    ⟨0x30, .pc32, "__exp2f_data", (-4)⟩, ⟨0x49, .pc32, "__exp2f_data", 316⟩,
    ⟨0x5f, .pc32, "__exp2f_data", 300⟩, ⟨0x78, .pc32, ".rodata", 1972⟩,
    ⟨0x84, .pc32, "__exp2f_data", 308⟩, ⟨0xab, .pc32, ".rodata", 1872⟩,
    ⟨0xb5, .pc32, ".rodata", 1876⟩, ⟨0xc5, .plt32, "__math_uflowf", (-4)⟩,
    ⟨0xd1, .plt32, "__math_oflowf", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xa (.node 0x1b (.node 0x45 (.node 0x94 .nil .nil)
    (.node 0xd0 .nil .nil)) (.node 0x6c (.node 0xb1 .nil .nil) .nil)) (.node 0x34 (.node 0x57
    (.node 0xa1 .nil .nil) .nil) (.node 0x80 (.node 0xc4 .nil .nil) .nil))) (.node 0x11
    (.node 0x25 (.node 0x50 (.node 0x99 .nil .nil) (.node 0xd9 .nil .nil)) (.node 0x74
    (.node 0xbc .nil .nil) .nil)) (.node 0x3c (.node 0x63 (.node 0xa8 .nil .nil) .nil) (.node 0x8c
    (.node 0xcd .nil .nil) .nil)))) (.node 0x8 (.node 0xe (.node 0x1d (.node 0x4d
    (.node 0x98 .nil .nil) (.node 0xd5 .nil .nil)) (.node 0x70 (.node 0xb9 .nil .nil) .nil))
    (.node 0x38 (.node 0x5b (.node 0xa6 .nil .nil) .nil) (.node 0x88
    (.node 0xc9 .nil .nil) .nil))) (.node 0x16 (.node 0x2d (.node 0x54
    (.node 0x9f .nil .nil) .nil) (.node 0x7c (.node 0xc2 .nil .nil) .nil)) (.node 0x41 (.node 0x67
    (.node 0xaf .nil .nil) .nil) (.node 0x90 (.node 0xce .nil .nil) .nil)))))
  firsts := (.node 0x0 (.node 0x8 (.node 0x21 (.node 0x2a .nil .nil) .nil) (.node 0x25
    (.node 0x2e .nil .nil) .nil)) (.node 0x15 (.node 0x23 (.node 0x2c .nil .nil) .nil) (.node 0x27
    (.node 0x30 .nil .nil) .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 3, 2, 2, 3, 1] (.node [3, 2, 2, 2, 3, 2, 3, 2, 2, 2, 2, 3, 2] (.node [2, 1]
    (.node [2, 0] .nil .nil) .nil) (.node [4, 1] (.node [2, 0] .nil .nil) .nil))
    (.node [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] (.node [3, 1] (.node [3, 3] .nil .nil) .nil)
    (.node [2, 4, 1] (.node [2, 3] .nil .nil) .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffa (.node 0x6dff81f940fff8 (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ff7f .nil .nil) .nil)) (.node 0x6dff81fbc0ffff (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81fdc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b10 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 48) (pxorXmmXmmEffect (π.pc code 48) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 56) (.exec (π.pc code 48) (fun s => s.RIP = (π.pc code 48)) (pxorXmmXmmEffect (π.pc code 48) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 57) (.out (π.pc code 49) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 49) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 49) (ForAllInputs (DataRetPre (π.pc code 49))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 55), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b9 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 46) (xorR32R32Effect (π.pc code 46) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 46) (fun s => s.RIP = (π.pc code 46)) (xorR32R32Effect (π.pc code 46) 2 7 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.fn "__math_oflowf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 44) (addssXmmXmmEffect (π.pc code 44) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 23, 39]
    (.letOp (n := 56) (.out (π.pc code 44) (addssXmmXmmEffect (π.pc code 44) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[23, 23, 39]
    (.letOp (n := 57) (.exec (π.pc code 44) (FpMasked (fun s => s.RIP = (π.pc code 44))) (addssXmmXmmEffect (π.pc code 44) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[23, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 45) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 59) (.out (π.pc code 45) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 45) (ForAllInputs (DataRetPre (π.pc code 45))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 59), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 61) (some ⟨58, by decide⟩))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 42) (xorR32R32Effect (π.pc code 42) 2 7 7) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 42) (fun s => s.RIP = (π.pc code 42)) (xorR32R32Effect (π.pc code 42) 2 7 7) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.fn "__math_uflowf", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 39) (movssXmmM32Effect (π.pc code 39) 8 2 (.rip (π.rel32 code 8))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 39) (ForAllInputs (DataLoadPre (π.pc code 39) (fun s => AddrMode.addr (.rip (π.rel32 code 8)) s ((π.pc code 39) + BitVec.ofNat 64 8)) 4)) (movssXmmM32Effect (π.pc code 39) 8 2 (.rip (π.rel32 code 8))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 40) (comissXmmXmmEffect (π.pc code 40) 3 2 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 40) (comissXmmXmmEffect (π.pc code 40) 3 2 0) (EffectPart.reads (.flag .CF) [.xmm 2, .xmm 0, .mxcsr] []) (.flag .CF)) #v[55, 23, 39]
    (.letOp (n := 59) (.out (π.pc code 40) (comissXmmXmmEffect (π.pc code 40) 3 2 0) (EffectPart.reads (.flag .ZF) [.xmm 2, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[55, 23, 39]
    (.letOp (n := 60) (.exec (π.pc code 40) (FpMasked (fun s => s.RIP = (π.pc code 40))) (comissXmmXmmEffect (π.pc code 40) 3 2 0) (Reg.operands [.xmm 2, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 61) (.pure (condOp 6)) #v[58, 59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (19, 59), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 7, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (19, 59), (22, 22), (23, 23), (24, 24), (25, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 37) (comissXmmM32Effect (π.pc code 37) 7 0 (.rip (π.rel32 code 7))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[23, 39]
    (.letOp (n := 56) (.out (π.pc code 37) (comissXmmM32Effect (π.pc code 37) 7 0 (.rip (π.rel32 code 7))) (EffectPart.reads (.flag .CF) [.xmm 0, .mxcsr] []) (.flag .CF)) #v[23, 39]
    (.letOp (n := 57) (.out (π.pc code 37) (comissXmmM32Effect (π.pc code 37) 7 0 (.rip (π.rel32 code 7))) (EffectPart.reads (.flag .ZF) [.xmm 0, .mxcsr] []) (.flag .ZF)) #v[23, 39]
    (.letOp (n := 58) (.exec (π.pc code 37) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 37) (fun s => AddrMode.addr (.rip (π.rel32 code 7)) s ((π.pc code 37) + BitVec.ofNat 64 7)) 4))) (comissXmmM32Effect (π.pc code 37) 7 0 (.rip (π.rel32 code 7))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[23, 39]
    (.letOp (n := 59) (.pure (condOp 7)) #v[56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 9, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 56), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 35) (cmpEaxImm32Effect (π.pc code 35) 0x7f7) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[0]
    (.letOp (n := 56) (.out (π.pc code 35) (cmpEaxImm32Effect (π.pc code 35) 0x7f7) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 35) (fun s => s.RIP = (π.pc code 35)) (cmpEaxImm32Effect (π.pc code 35) 0x7f7) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 58) (.pure (condOp 7)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 8, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 55), (19, 56), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 33) (cmpR32Imm32Effect (π.pc code 33) 6 2 0xff800000) (EffectPart.reads (.flag .ZF) [.gpr 2] []) (.flag .ZF)) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 33) (fun s => s.RIP = (π.pc code 33)) (cmpR32Imm32Effect (π.pc code 33) 6 2 0xff800000) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 10, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 21) (addR64M64Effect (π.pc code 21) 0 (.sib 2 (some 1) 3 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2, .gpr 1] []) (.reg (.gpr 0))) #v[0, 2, 1]
    (.letOp (n := 56) (.exec (π.pc code 21) (ForAllInputs (DataLoadPre (π.pc code 21) (fun s => AddrMode.addr (.sib 2 (some 1) 3 .none) s ((π.pc code 21) + BitVec.ofNat 64 4)) 8)) (addR64M64Effect (π.pc code 21) 0 (.sib 2 (some 1) 3 .none)) (Reg.operands [.gpr 0, .gpr 2, .gpr 1] [])) #v[0, 2, 1]
    (.letOp (n := 57) (.out (π.pc code 22) (movqXmmR64Effect (π.pc code 22) 5 3 0) (EffectPart.reads (.reg (.xmm 3)) [.gpr 0] []) (.reg (.xmm 3))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 22) (fun s => s.RIP = (π.pc code 22)) (movqXmmR64Effect (π.pc code 22) 5 3 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 23) (mulsdXmmXmmEffect (π.pc code 23) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[25, 24, 39]
    (.letOp (n := 60) (.out (π.pc code 23) (mulsdXmmXmmEffect (π.pc code 23) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[25, 24, 39]
    (.letOp (n := 61) (.exec (π.pc code 23) (FpMasked (fun s => s.RIP = (π.pc code 23))) (mulsdXmmXmmEffect (π.pc code 23) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[25, 24, 39]
    (.letOp (n := 62) (.out (π.pc code 24) (mulsdXmmXmmEffect (π.pc code 24) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 24, 59]
    (.letOp (n := 63) (.out (π.pc code 24) (mulsdXmmXmmEffect (π.pc code 24) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 24, 59]
    (.letOp (n := 64) (.exec (π.pc code 24) (FpMasked (fun s => s.RIP = (π.pc code 24))) (mulsdXmmXmmEffect (π.pc code 24) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 24, 59]
    (.letOp (n := 65) (.out (π.pc code 25) (addsdXmmM64Effect (π.pc code 25) 8 2 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[60, 62]
    (.letOp (n := 66) (.out (π.pc code 25) (addsdXmmM64Effect (π.pc code 25) 8 2 (.rip (π.rel32 code 5))) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .mxcsr] []) (.reg (.xmm 2))) #v[60, 62]
    (.letOp (n := 67) (.exec (π.pc code 25) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 25) (fun s => AddrMode.addr (.rip (π.rel32 code 5)) s ((π.pc code 25) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 25) 8 2 (.rip (π.rel32 code 5))) (Reg.operands [.xmm 2, .mxcsr] [])) #v[60, 62]
    (.letOp (n := 68) (.out (π.pc code 26) (mulsdXmmXmmEffect (π.pc code 26) 4 1 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 24, 65]
    (.letOp (n := 69) (.out (π.pc code 26) (mulsdXmmXmmEffect (π.pc code 26) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 24, 65]
    (.letOp (n := 70) (.exec (π.pc code 26) (FpMasked (fun s => s.RIP = (π.pc code 26))) (mulsdXmmXmmEffect (π.pc code 26) 4 1 1) (Reg.operands [.xmm 1, .xmm 1, .mxcsr] [])) #v[24, 24, 65]
    (.letOp (n := 71) (.out (π.pc code 27) (addsdXmmM64Effect (π.pc code 27) 8 0 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[63, 68]
    (.letOp (n := 72) (.out (π.pc code 27) (addsdXmmM64Effect (π.pc code 27) 8 0 (.rip (π.rel32 code 6))) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[63, 68]
    (.letOp (n := 73) (.exec (π.pc code 27) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 27) (fun s => AddrMode.addr (.rip (π.rel32 code 6)) s ((π.pc code 27) + BitVec.ofNat 64 8)) 8))) (addsdXmmM64Effect (π.pc code 27) 8 0 (.rip (π.rel32 code 6))) (Reg.operands [.xmm 0, .mxcsr] [])) #v[63, 68]
    (.letOp (n := 74) (.out (π.pc code 28) (mulsdXmmXmmEffect (π.pc code 28) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[72, 69, 71]
    (.letOp (n := 75) (.out (π.pc code 28) (mulsdXmmXmmEffect (π.pc code 28) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[72, 69, 71]
    (.letOp (n := 76) (.exec (π.pc code 28) (FpMasked (fun s => s.RIP = (π.pc code 28))) (mulsdXmmXmmEffect (π.pc code 28) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[72, 69, 71]
    (.letOp (n := 77) (.out (π.pc code 29) (addsdXmmXmmEffect (π.pc code 29) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[75, 66, 74]
    (.letOp (n := 78) (.out (π.pc code 29) (addsdXmmXmmEffect (π.pc code 29) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[75, 66, 74]
    (.letOp (n := 79) (.exec (π.pc code 29) (FpMasked (fun s => s.RIP = (π.pc code 29))) (addsdXmmXmmEffect (π.pc code 29) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[75, 66, 74]
    (.letOp (n := 80) (.out (π.pc code 30) (mulsdXmmXmmEffect (π.pc code 30) 4 0 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[78, 57, 77]
    (.letOp (n := 81) (.out (π.pc code 30) (mulsdXmmXmmEffect (π.pc code 30) 4 0 3) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 3, .mxcsr] []) (.reg (.xmm 0))) #v[78, 57, 77]
    (.letOp (n := 82) (.exec (π.pc code 30) (FpMasked (fun s => s.RIP = (π.pc code 30))) (mulsdXmmXmmEffect (π.pc code 30) 4 0 3) (Reg.operands [.xmm 0, .xmm 3, .mxcsr] [])) #v[78, 57, 77]
    (.letOp (n := 83) (.out (π.pc code 31) (cvtsd2ssXmmXmmEffect (π.pc code 31) 4 0 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[81, 81, 80]
    (.letOp (n := 84) (.out (π.pc code 31) (cvtsd2ssXmmXmmEffect (π.pc code 31) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0, .mxcsr] []) (.reg (.xmm 0))) #v[81, 81, 80]
    (.letOp (n := 85) (.exec (π.pc code 31) (FpMasked (fun s => s.RIP = (π.pc code 31))) (cvtsd2ssXmmXmmEffect (π.pc code 31) 4 0 0) (Reg.operands [.xmm 0, .xmm 0, .mxcsr] [])) #v[81, 81, 80]
    (.letOp (n := 86) (.out (π.pc code 32) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 87) (.out (π.pc code 32) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 88) (.exec (π.pc code 32) (ForAllInputs (DataRetPre (π.pc code 32))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 87), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 84), (24, 69), (25, 66), (26, 57), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 83), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 89) (some ⟨86, by decide⟩))))))))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (mulsdXmmM64Effect (π.pc code 8) 8 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 8) (mulsdXmmM64Effect (π.pc code 8) 8 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 8) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 8) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 8) 8 1 (.rip (π.rel32 code 0))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.letOp (n := 58) (.out (π.pc code 9) (movsdXmmM64Effect (π.pc code 9) 8 2 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 9) (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 9) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 9) 8 2 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 10) (leaR64Effect (π.pc code 10) 2 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (leaR64Effect (π.pc code 10) 2 (.rip (π.rel32 code 2))) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 11) (movapdXmmXmmEffect (π.pc code 11) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 2] []) (.reg (.xmm 0))) #v[58]
    (.letOp (n := 63) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movapdXmmXmmEffect (π.pc code 11) 4 0 2) (Reg.operands [.xmm 2] [])) #v[58]
    (.letOp (n := 64) (.out (π.pc code 12) (addsdXmmXmmEffect (π.pc code 12) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[62, 56, 55]
    (.letOp (n := 65) (.out (π.pc code 12) (addsdXmmXmmEffect (π.pc code 12) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[62, 56, 55]
    (.letOp (n := 66) (.exec (π.pc code 12) (FpMasked (fun s => s.RIP = (π.pc code 12))) (addsdXmmXmmEffect (π.pc code 12) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[62, 56, 55]
    (.letOp (n := 67) (.out (π.pc code 13) (movqR64XmmEffect (π.pc code 13) 5 0 0) (EffectPart.reads (.reg (.gpr 0)) [.xmm 0] []) (.reg (.gpr 0))) #v[65]
    (.letOp (n := 68) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movqR64XmmEffect (π.pc code 13) 5 0 0) (Reg.operands [.xmm 0] [])) #v[65]
    (.letOp (n := 69) (.out (π.pc code 14) (subsdXmmXmmEffect (π.pc code 14) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[65, 58, 64]
    (.letOp (n := 70) (.out (π.pc code 14) (subsdXmmXmmEffect (π.pc code 14) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[65, 58, 64]
    (.letOp (n := 71) (.exec (π.pc code 14) (FpMasked (fun s => s.RIP = (π.pc code 14))) (subsdXmmXmmEffect (π.pc code 14) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[65, 58, 64]
    (.letOp (n := 72) (.out (π.pc code 15) (movsdXmmM64Effect (π.pc code 15) 8 2 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 2)) [] []) (.reg (.xmm 2))) #v[]
    (.letOp (n := 73) (.exec (π.pc code 15) (ForAllInputs (DataLoadPre (π.pc code 15) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 15) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 15) 8 2 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 74) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0] []) (.reg (.gpr 1))) #v[67]
    (.letOp (n := 75) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 1 0) (Reg.operands [.gpr 0] [])) #v[67]
    (.letOp (n := 76) (.out (π.pc code 17) (shlR64Effect (π.pc code 17) 4 0 47) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[67]
    (.letOp (n := 77) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (shlR64Effect (π.pc code 17) 4 0 47) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[67]
    (.letOp (n := 78) (.out (π.pc code 18) (andR32Imm8Effect (π.pc code 18) 3 1 0x1f) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1] []) (.reg (.gpr 1))) #v[74]
    (.letOp (n := 79) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (andR32Imm8Effect (π.pc code 18) 3 1 0x1f) (Reg.operands [.gpr 1] [])) #v[74]
    (.letOp (n := 80) (.out (π.pc code 19) (subsdXmmXmmEffect (π.pc code 19) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[56, 70, 69]
    (.letOp (n := 81) (.out (π.pc code 19) (subsdXmmXmmEffect (π.pc code 19) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[56, 70, 69]
    (.letOp (n := 82) (.exec (π.pc code 19) (FpMasked (fun s => s.RIP = (π.pc code 19))) (subsdXmmXmmEffect (π.pc code 19) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[56, 70, 69]
    (.letOp (n := 83) (.out (π.pc code 20) (movsdXmmM64Effect (π.pc code 20) 8 0 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.xmm 0)) [] []) (.reg (.xmm 0))) #v[]
    (.letOp (n := 84) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.rip (π.rel32 code 4)) s ((π.pc code 20) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 20) 8 0 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 76), (1, 78), (2, 60), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 83), (24, 81), (25, 72), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 80), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 85⟩)))))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movdR32XmmEffect (π.pc code 0) 4 2 0) (EffectPart.reads (.reg (.gpr 2)) [.xmm 0] []) (.reg (.gpr 2))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movdR32XmmEffect (π.pc code 0) 4 2 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 1) (pxorXmmXmmEffect (π.pc code 1) 4 1 1) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 1] []) (.reg (.xmm 1))) #v[24, 24]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (pxorXmmXmmEffect (π.pc code 1) 4 1 1) (Reg.operands [.xmm 1, .xmm 1] [])) #v[24, 24]
    (.letOp (n := 59) (.out (π.pc code 2) (movR32R32Effect (π.pc code 2) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR32R32Effect (π.pc code 2) 2 0 2) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 61) (.out (π.pc code 3) (cvtss2sdXmmXmmEffect (π.pc code 3) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[57, 23, 39]
    (.letOp (n := 62) (.out (π.pc code 3) (cvtss2sdXmmXmmEffect (π.pc code 3) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[57, 23, 39]
    (.letOp (n := 63) (.exec (π.pc code 3) (FpMasked (fun s => s.RIP = (π.pc code 3))) (cvtss2sdXmmXmmEffect (π.pc code 3) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[57, 23, 39]
    (.letOp (n := 64) (.out (π.pc code 4) (shrR32Effect (π.pc code 4) 3 0 20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 0))) #v[59]
    (.letOp (n := 65) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (shrR32Effect (π.pc code 4) 3 0 20) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[59]
    (.letOp (n := 66) (.out (π.pc code 5) (andEaxImm32Effect (π.pc code 5) 0x7ff) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[64]
    (.letOp (n := 67) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (andEaxImm32Effect (π.pc code 5) 0x7ff) (Reg.operands [.gpr 0] [])) #v[64]
    (.letOp (n := 68) (.out (π.pc code 6) (cmpEaxImm32Effect (π.pc code 6) 0x42a) (EffectPart.reads (.flag .CF) [.gpr 0] []) (.flag .CF)) #v[66]
    (.letOp (n := 69) (.out (π.pc code 6) (cmpEaxImm32Effect (π.pc code 6) 0x42a) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[66]
    (.letOp (n := 70) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (cmpEaxImm32Effect (π.pc code 6) 0x42a) (Reg.operands [.gpr 0] [])) #v[66]
    (.letOp (n := 71) (.pure (condOp 7)) #v[68, 69]
    (.terminate (.condBr (Fin.last 71) ⟨.local 3, RegMap.args [(0, 66), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 68), (19, 69), (22, 22), (23, 23), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩ ⟨.local 1, RegMap.args [(0, 66), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 68), (19, 69), (22, 22), (23, 23), (24, 62), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 72⟩))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node (b5 π) (.node
    (b9 π) .nil .nil) .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) (.node (b10 π) .nil .nil) .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"expf", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x407c0b : Nat := 0
noncomputable abbrev block_0x407c28 : Nat := 1
noncomputable abbrev block_0x407c6e : Nat := 2
noncomputable abbrev block_0x407ca4 : Nat := 3
noncomputable abbrev block_0x407cac : Nat := 4
noncomputable abbrev block_0x407cb3 : Nat := 5
noncomputable abbrev block_0x407cbc : Nat := 6
noncomputable abbrev block_0x407ccd : Nat := 7
noncomputable abbrev block_0x407cd4 : Nat := 8
noncomputable abbrev block_0x407cd9 : Nat := 9
noncomputable abbrev block_0x407ce0 : Nat := 10

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 11 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 11 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.expf
