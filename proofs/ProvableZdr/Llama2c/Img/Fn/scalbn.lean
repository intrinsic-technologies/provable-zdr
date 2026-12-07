/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Shl
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.scalbn

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x81, 0xFF, 0xFF, 0x03, 0x00, 0x00, 0x7E, 0x30, 0xF2, 0x0F, 0x10, 0x0D, 0x00, 0x00, 0x00, 0x00,
    0xF2, 0x0F, 0x59, 0xC1, 0x81, 0xFF, 0xFE, 0x07, 0x00, 0x00, 0x7E, 0x2A, 0xF2, 0x0F, 0x59, 0xC1,
    0x81, 0xEF, 0xFE, 0x07, 0x00, 0x00, 0xB8, 0xFF, 0x03, 0x00, 0x00, 0x39, 0xC7, 0x0F, 0x4F, 0xF8,
    0x81, 0xC7, 0xFF, 0x03, 0x00, 0x00, 0xEB, 0x0E, 0x81, 0xFF, 0x02, 0xFC, 0xFF, 0xFF, 0x7C, 0x14,
    0x81, 0xC7, 0xFF, 0x03, 0x00, 0x00, 0x48, 0xC1, 0xE7, 0x34, 0x66, 0x48, 0x0F, 0x6E, 0xD7, 0xF2,
    0x0F, 0x59, 0xC2, 0xC3, 0xF2, 0x0F, 0x10, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x8D, 0x87, 0xC9, 0x03,
    0x00, 0x00, 0xF2, 0x0F, 0x59, 0xC1, 0x3D, 0x02, 0xFC, 0xFF, 0xFF, 0x7C, 0x08, 0x81, 0xC7, 0xC8,
    0x07, 0x00, 0x00, 0xEB, 0xD1, 0xF2, 0x0F, 0x59, 0xC1, 0x81, 0xC7, 0x92, 0x07, 0x00, 0x00, 0xB8,
    0x02, 0xFC, 0xFF, 0xFF, 0x39, 0xC7, 0x0F, 0x4C, 0xF8, 0xEB, 0xB5]
  instrs := [(0x0, 6), (0x6, 2), (0x8, 8), (0x10, 4), (0x14, 6), (0x1a, 2), (0x1c, 4), (0x20, 6),
    (0x26, 5), (0x2b, 2), (0x2d, 3), (0x30, 6), (0x36, 2), (0x38, 6), (0x3e, 2), (0x40, 6),
    (0x46, 4), (0x4a, 5), (0x4f, 4), (0x53, 1), (0x54, 8), (0x5c, 6), (0x62, 4), (0x66, 5),
    (0x6b, 2), (0x6d, 6), (0x73, 2), (0x75, 4), (0x79, 6), (0x7f, 5), (0x84, 2), (0x86, 3),
    (0x89, 2)]
  relocs := [⟨0xc, .pc32, ".rodata", 2164⟩, ⟨0x58, .pc32, ".rodata", 2172⟩]
  links := []
  offsets := (.node 0x0 (.node 0x6 (.node 0x10 (.node 0x20 (.node 0x40
    (.node 0x86 .nil .nil) .nil) (.node 0x66 .nil .nil)) (.node 0x30 (.node 0x53 .nil .nil)
    (.node 0x75 .nil .nil))) (.node 0x1a (.node 0x2b (.node 0x4a .nil .nil)
    (.node 0x6d .nil .nil)) (.node 0x38 (.node 0x5c .nil .nil) (.node 0x7f .nil .nil))))
    (.node 0x8 (.node 0x14 (.node 0x26 (.node 0x46 (.node 0x89 .nil .nil) .nil)
    (.node 0x6b .nil .nil)) (.node 0x36 (.node 0x54 .nil .nil) (.node 0x79 .nil .nil)))
    (.node 0x1c (.node 0x2d (.node 0x4f .nil .nil) (.node 0x73 .nil .nil)) (.node 0x3e
    (.node 0x62 .nil .nil) (.node 0x84 .nil .nil)))))
  firsts := (.node 0x0 (.node 0x2 (.node 0xd (.node 0x19 .nil .nil) .nil) (.node 0x10 .nil .nil))
    (.node 0x6 (.node 0xf (.node 0x1b .nil .nil) .nil) (.node 0x14 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0fbff, 0x6dff81ffc0fbff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [4, 1] (.node [2, 3, 4, 1] (.node [3, 1] (.node [2, 0] .nil .nil) .nil)
    (.node [2, 2, 3, 3] .nil .nil)) (.node [3, 2, 2, 4, 2, 2, 0] (.node [2]
    (.node [3, 2, 2, 3, 2, 0] .nil .nil) .nil) (.node [2, 2, 3, 3, 1] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81fdc0fbff (.node 0x6dff81fcc0fbff (.node 0x6dff81fdc0fbff
    (.node 0x6dff81fdc0fbff .nil .nil) .nil) (.node 0x6dff81fdc0fbff .nil .nil))
    (.node 0x6dff81fdc0fbfe (.node 0x6dff81fdc0fbff (.node 0x6dff81fdc0fbfe .nil .nil) .nil)
    (.node 0x6dff81fcc0fbfe .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b8 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 27) (mulsdXmmXmmEffect (π.pc code 27) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 24, 39]
    (.letOp (n := 56) (.out (π.pc code 27) (mulsdXmmXmmEffect (π.pc code 27) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 24, 39]
    (.letOp (n := 57) (.exec (π.pc code 27) (FpMasked (fun s => s.RIP = (π.pc code 27))) (mulsdXmmXmmEffect (π.pc code 27) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 28) (addR32Imm32Effect (π.pc code 28) 6 7 0x792) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 28) (fun s => s.RIP = (π.pc code 28)) (addR32Imm32Effect (π.pc code 28) 6 7 0x792) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 60) (.out (π.pc code 29) (movR32Imm32Effect (π.pc code 29) 5 0 0xfffffc02) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 29) (fun s => s.RIP = (π.pc code 29)) (movR32Imm32Effect (π.pc code 29) 5 0 0xfffffc02) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 30) (cmpR32R32Effect (π.pc code 30) 2 7 0) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 0] []) (.flag .SF)) #v[58, 60]
    (.letOp (n := 63) (.out (π.pc code 30) (cmpR32R32Effect (π.pc code 30) 2 7 0) (EffectPart.reads (.flag .OF) [.gpr 7, .gpr 0] []) (.flag .OF)) #v[58, 60]
    (.letOp (n := 64) (.exec (π.pc code 30) (fun s => s.RIP = (π.pc code 30)) (cmpR32R32Effect (π.pc code 30) 2 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[58, 60]
    (.letOp (n := 65) (.out (π.pc code 31) (atFlags (condHolds 12) (cmovR32R32Effect (π.pc code 31) 3 7 0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF]) (.reg (.gpr 7))) #v[58, 60, 62, 63]
    (.letOp (n := 66) (.exec (π.pc code 31) (fun s => s.RIP = (π.pc code 31)) (atFlags (condHolds 12) (cmovR32R32Effect (π.pc code 31) 3 7 0)) (Reg.operands [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.SF, .OF])) #v[58, 60, 62, 63]
    (.terminate (.br ⟨.local 4, RegMap.args [(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 65), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 62), (21, 63), (22, 22), (23, 56), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 25) (addR32Imm32Effect (π.pc code 25) 6 7 0x7c8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 25) (fun s => s.RIP = (π.pc code 25)) (addR32Imm32Effect (π.pc code 25) 6 7 0x7c8) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (movsdXmmM64Effect (π.pc code 20) 8 1 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 20) (ForAllInputs (DataLoadPre (π.pc code 20) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 20) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 20) 8 1 (.rip (π.rel32 code 1))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 21) (leaR32Effect (π.pc code 21) 6 0 (.base 7 (.d32 0x3c9))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (leaR32Effect (π.pc code 21) 6 0 (.base 7 (.d32 0x3c9))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 22) (mulsdXmmXmmEffect (π.pc code 22) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 22) (mulsdXmmXmmEffect (π.pc code 22) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 55, 39]
    (.letOp (n := 61) (.exec (π.pc code 22) (FpMasked (fun s => s.RIP = (π.pc code 22))) (mulsdXmmXmmEffect (π.pc code 22) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 55, 39]
    (.letOp (n := 62) (.out (π.pc code 23) (cmpEaxImm32Effect (π.pc code 23) 0xfffffc02) (EffectPart.reads (.flag .SF) [.gpr 0] []) (.flag .SF)) #v[57]
    (.letOp (n := 63) (.out (π.pc code 23) (cmpEaxImm32Effect (π.pc code 23) 0xfffffc02) (EffectPart.reads (.flag .OF) [.gpr 0] []) (.flag .OF)) #v[57]
    (.letOp (n := 64) (.exec (π.pc code 23) (fun s => s.RIP = (π.pc code 23)) (cmpEaxImm32Effect (π.pc code 23) 0xfffffc02) (Reg.operands [.gpr 0] [])) #v[57]
    (.letOp (n := 65) (.pure (condOp 12)) #v[62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 8, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 62), (21, 63), (22, 22), (23, 60), (24, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 7, RegMap.args [(0, 57), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 62), (21, 63), (22, 22), (23, 60), (24, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (shlR64Effect (π.pc code 16) 4 7 52) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (shlR64Effect (π.pc code 16) 4 7 52) (Reg.operands [.gpr 7, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 17) (movqXmmR64Effect (π.pc code 17) 5 2 7) (EffectPart.reads (.reg (.xmm 2)) [.gpr 7] []) (.reg (.xmm 2))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movqXmmR64Effect (π.pc code 17) 5 2 7) (Reg.operands [.gpr 7] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 18) (mulsdXmmXmmEffect (π.pc code 18) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[23, 57, 39]
    (.letOp (n := 60) (.out (π.pc code 18) (mulsdXmmXmmEffect (π.pc code 18) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[23, 57, 39]
    (.letOp (n := 61) (.exec (π.pc code 18) (FpMasked (fun s => s.RIP = (π.pc code 18))) (mulsdXmmXmmEffect (π.pc code 18) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[23, 57, 39]
    (.letOp (n := 62) (.out (π.pc code 19) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 63) (.out (π.pc code 19) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 19) (ForAllInputs (DataRetPre (π.pc code 19))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 60), (24, 24), (25, 57), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 59), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65) (some ⟨62, by decide⟩))))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 15) (addR32Imm32Effect (π.pc code 15) 6 7 0x3ff) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (addR32Imm32Effect (π.pc code 15) 6 7 0x3ff) (Reg.operands [.gpr 7] [])) #v[7]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (cmpR32Imm32Effect (π.pc code 13) 6 7 0xfffffc02) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[7]
    (.letOp (n := 56) (.out (π.pc code 13) (cmpR32Imm32Effect (π.pc code 13) 6 7 0xfffffc02) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[7]
    (.letOp (n := 57) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (cmpR32Imm32Effect (π.pc code 13) 6 7 0xfffffc02) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 58) (.pure (condOp 12)) #v[55, 56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 6, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (20, 55), (21, 56), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (mulsdXmmXmmEffect (π.pc code 6) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 24, 39]
    (.letOp (n := 56) (.out (π.pc code 6) (mulsdXmmXmmEffect (π.pc code 6) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 24, 39]
    (.letOp (n := 57) (.exec (π.pc code 6) (FpMasked (fun s => s.RIP = (π.pc code 6))) (mulsdXmmXmmEffect (π.pc code 6) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 24, 39]
    (.letOp (n := 58) (.out (π.pc code 7) (subR32Imm32Effect (π.pc code 7) 6 7 0x7fe) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR32Imm32Effect (π.pc code 7) 6 7 0x7fe) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 60) (.out (π.pc code 8) (movR32Imm32Effect (π.pc code 8) 5 0 0x3ff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 61) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR32Imm32Effect (π.pc code 8) 5 0 0x3ff) (Reg.operands [] [])) #v[]
    (.letOp (n := 62) (.out (π.pc code 9) (cmpR32R32Effect (π.pc code 9) 2 7 0) (EffectPart.reads (.flag .ZF) [.gpr 7, .gpr 0] []) (.flag .ZF)) #v[58, 60]
    (.letOp (n := 63) (.out (π.pc code 9) (cmpR32R32Effect (π.pc code 9) 2 7 0) (EffectPart.reads (.flag .SF) [.gpr 7, .gpr 0] []) (.flag .SF)) #v[58, 60]
    (.letOp (n := 64) (.out (π.pc code 9) (cmpR32R32Effect (π.pc code 9) 2 7 0) (EffectPart.reads (.flag .OF) [.gpr 7, .gpr 0] []) (.flag .OF)) #v[58, 60]
    (.letOp (n := 65) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (cmpR32R32Effect (π.pc code 9) 2 7 0) (Reg.operands [.gpr 7, .gpr 0] [])) #v[58, 60]
    (.letOp (n := 66) (.out (π.pc code 10) (atFlags (condHolds 15) (cmovR32R32Effect (π.pc code 10) 3 7 0)) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 7))) #v[58, 60, 62, 63, 64]
    (.letOp (n := 67) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (atFlags (condHolds 15) (cmovR32R32Effect (π.pc code 10) 3 7 0)) (Reg.operands [.gpr 7, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[58, 60, 62, 63, 64]
    (.letOp (n := 68) (.out (π.pc code 11) (addR32Imm32Effect (π.pc code 11) 6 7 0x3ff) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[66]
    (.letOp (n := 69) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (addR32Imm32Effect (π.pc code 11) 6 7 0x3ff) (Reg.operands [.gpr 7] [])) #v[66]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 60), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 68), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 56), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 55), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 70⟩))))))))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (movsdXmmM64Effect (π.pc code 2) 8 1 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 1)) [] []) (.reg (.xmm 1))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 2) (ForAllInputs (DataLoadPre (π.pc code 2) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 2) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 2) 8 1 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 3) (mulsdXmmXmmEffect (π.pc code 3) 4 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[23, 55, 39]
    (.letOp (n := 58) (.out (π.pc code 3) (mulsdXmmXmmEffect (π.pc code 3) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.xmm 0))) #v[23, 55, 39]
    (.letOp (n := 59) (.exec (π.pc code 3) (FpMasked (fun s => s.RIP = (π.pc code 3))) (mulsdXmmXmmEffect (π.pc code 3) 4 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[23, 55, 39]
    (.letOp (n := 60) (.out (π.pc code 4) (cmpR32Imm32Effect (π.pc code 4) 6 7 0x7fe) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 61) (.out (π.pc code 4) (cmpR32Imm32Effect (π.pc code 4) 6 7 0x7fe) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[7]
    (.letOp (n := 62) (.out (π.pc code 4) (cmpR32Imm32Effect (π.pc code 4) 6 7 0x7fe) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[7]
    (.letOp (n := 63) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (cmpR32Imm32Effect (π.pc code 4) 6 7 0x7fe) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 64) (.pure (condOp 14)) #v[60, 61, 62]
    (.terminate (.condBr (Fin.last 64) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (20, 61), (21, 62), (22, 22), (23, 58), (24, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 60), (20, 61), (21, 62), (22, 22), (23, 58), (24, 55), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 65⟩)))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (cmpR32Imm32Effect (π.pc code 0) 6 7 0x3ff) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 56) (.out (π.pc code 0) (cmpR32Imm32Effect (π.pc code 0) 6 7 0x3ff) (EffectPart.reads (.flag .SF) [.gpr 7] []) (.flag .SF)) #v[7]
    (.letOp (n := 57) (.out (π.pc code 0) (cmpR32Imm32Effect (π.pc code 0) 6 7 0x3ff) (EffectPart.reads (.flag .OF) [.gpr 7] []) (.flag .OF)) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (cmpR32Imm32Effect (π.pc code 0) 6 7 0x3ff) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.pure (condOp 14)) #v[55, 56, 57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 3, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (20, 56), (21, 57), (22, 22), (23, 23), (24, 24), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) (.node (b8 π) .nil .nil) .nil) (.node
    (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"scalbn", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40ea60 : Nat := 0
noncomputable abbrev block_0x40ea68 : Nat := 1
noncomputable abbrev block_0x40ea7c : Nat := 2
noncomputable abbrev block_0x40ea98 : Nat := 3
noncomputable abbrev block_0x40eaa0 : Nat := 4
noncomputable abbrev block_0x40eaa6 : Nat := 5
noncomputable abbrev block_0x40eab4 : Nat := 6
noncomputable abbrev block_0x40eacd : Nat := 7
noncomputable abbrev block_0x40ead5 : Nat := 8

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 9 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 9 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.scalbn
