/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Addsd
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cvtsd2ss
import X86Proofs.Lift.Generated.Footprints.Movapd
import X86Proofs.Lift.Generated.Footprints.Movsd
import X86Proofs.Lift.Generated.Footprints.Mulsd
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Subsd
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__sindf

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x66, 0x0F, 0x28, 0xC8, 0x66, 0x0F, 0x28, 0xE0, 0xF2, 0x0F, 0x10, 0x1D, 0x00, 0x00, 0x00, 0x00,
    0xF2, 0x0F, 0x59, 0xC8, 0xF2, 0x0F, 0x59, 0xE1, 0x66, 0x0F, 0x28, 0xD1, 0xF2, 0x0F, 0x59, 0xD1,
    0xF2, 0x0F, 0x59, 0xD9, 0xF2, 0x0F, 0x59, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x5C, 0x1D,
    0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x5C, 0x0D, 0x00, 0x00, 0x00, 0x00, 0xF2, 0x0F, 0x59, 0xD4,
    0xF2, 0x0F, 0x59, 0xCC, 0xF2, 0x0F, 0x59, 0xD3, 0xF2, 0x0F, 0x58, 0xC8, 0x66, 0x0F, 0xEF, 0xC0,
    0xF2, 0x0F, 0x58, 0xD1, 0xF2, 0x0F, 0x5A, 0xC2, 0xC3]
  instrs := [(0x0, 4), (0x4, 4), (0x8, 8), (0x10, 4), (0x14, 4), (0x18, 4), (0x1c, 4), (0x20, 4),
    (0x24, 8), (0x2c, 8), (0x34, 8), (0x3c, 4), (0x40, 4), (0x44, 4), (0x48, 4), (0x4c, 4),
    (0x50, 4), (0x54, 4), (0x58, 1)]
  relocs := [⟨0xc, .pc32, ".rodata", 2132⟩, ⟨0x28, .pc32, ".rodata", 2148⟩,
    ⟨0x30, .pc32, ".rodata", 2140⟩, ⟨0x38, .pc32, ".rodata", 2156⟩]
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0x10 (.node 0x20 (.node 0x4c .nil .nil) .nil)
    (.node 0x3c .nil .nil)) (.node 0x18 (.node 0x2c (.node 0x54 .nil .nil) .nil)
    (.node 0x44 .nil .nil))) (.node 0x8 (.node 0x14 (.node 0x24 (.node 0x50 .nil .nil) .nil)
    (.node 0x40 .nil .nil)) (.node 0x1c (.node 0x34 (.node 0x58 .nil .nil) .nil)
    (.node 0x48 .nil .nil))))
  firsts := (.node 0x0 (.node 0xa .nil .nil) .nil)

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 3, 3, 2, 3, 3, 3, 3] (.node [3, 3, 3, 3, 3, 2, 3, 3, 3] .nil .nil) .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81f0c0ffff (.node 0x6dff81ffc0ffff .nil .nil) .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 10) (subsdXmmM64Effect (π.pc code 10) 8 1 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[24, 39]
    (.letOp (n := 56) (.out (π.pc code 10) (subsdXmmM64Effect (π.pc code 10) 8 1 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[24, 39]
    (.letOp (n := 57) (.exec (π.pc code 10) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 10) (fun s => AddrMode.addr (.rip (π.rel32 code 3)) s ((π.pc code 10) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (π.pc code 10) 8 1 (.rip (π.rel32 code 3))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[24, 39]
    (.letOp (n := 58) (.out (π.pc code 11) (mulsdXmmXmmEffect (π.pc code 11) 4 2 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[25, 27, 55]
    (.letOp (n := 59) (.out (π.pc code 11) (mulsdXmmXmmEffect (π.pc code 11) 4 2 4) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 4, .mxcsr] []) (.reg (.xmm 2))) #v[25, 27, 55]
    (.letOp (n := 60) (.exec (π.pc code 11) (FpMasked (fun s => s.RIP = (π.pc code 11))) (mulsdXmmXmmEffect (π.pc code 11) 4 2 4) (Reg.operands [.xmm 2, .xmm 4, .mxcsr] [])) #v[25, 27, 55]
    (.letOp (n := 61) (.out (π.pc code 12) (mulsdXmmXmmEffect (π.pc code 12) 4 1 4) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.mxcsr))) #v[56, 27, 58]
    (.letOp (n := 62) (.out (π.pc code 12) (mulsdXmmXmmEffect (π.pc code 12) 4 1 4) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 4, .mxcsr] []) (.reg (.xmm 1))) #v[56, 27, 58]
    (.letOp (n := 63) (.exec (π.pc code 12) (FpMasked (fun s => s.RIP = (π.pc code 12))) (mulsdXmmXmmEffect (π.pc code 12) 4 1 4) (Reg.operands [.xmm 1, .xmm 4, .mxcsr] [])) #v[56, 27, 58]
    (.letOp (n := 64) (.out (π.pc code 13) (mulsdXmmXmmEffect (π.pc code 13) 4 2 3) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[59, 26, 61]
    (.letOp (n := 65) (.out (π.pc code 13) (mulsdXmmXmmEffect (π.pc code 13) 4 2 3) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 3, .mxcsr] []) (.reg (.xmm 2))) #v[59, 26, 61]
    (.letOp (n := 66) (.exec (π.pc code 13) (FpMasked (fun s => s.RIP = (π.pc code 13))) (mulsdXmmXmmEffect (π.pc code 13) 4 2 3) (Reg.operands [.xmm 2, .xmm 3, .mxcsr] [])) #v[59, 26, 61]
    (.letOp (n := 67) (.out (π.pc code 14) (addsdXmmXmmEffect (π.pc code 14) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[62, 23, 64]
    (.letOp (n := 68) (.out (π.pc code 14) (addsdXmmXmmEffect (π.pc code 14) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[62, 23, 64]
    (.letOp (n := 69) (.exec (π.pc code 14) (FpMasked (fun s => s.RIP = (π.pc code 14))) (addsdXmmXmmEffect (π.pc code 14) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[62, 23, 64]
    (.letOp (n := 70) (.out (π.pc code 15) (pxorXmmXmmEffect (π.pc code 15) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 71) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (pxorXmmXmmEffect (π.pc code 15) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 72) (.out (π.pc code 16) (addsdXmmXmmEffect (π.pc code 16) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[65, 68, 67]
    (.letOp (n := 73) (.out (π.pc code 16) (addsdXmmXmmEffect (π.pc code 16) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[65, 68, 67]
    (.letOp (n := 74) (.exec (π.pc code 16) (FpMasked (fun s => s.RIP = (π.pc code 16))) (addsdXmmXmmEffect (π.pc code 16) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[65, 68, 67]
    (.letOp (n := 75) (.out (π.pc code 17) (cvtsd2ssXmmXmmEffect (π.pc code 17) 4 0 2) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.mxcsr))) #v[70, 73, 72]
    (.letOp (n := 76) (.out (π.pc code 17) (cvtsd2ssXmmXmmEffect (π.pc code 17) 4 0 2) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 2, .mxcsr] []) (.reg (.xmm 0))) #v[70, 73, 72]
    (.letOp (n := 77) (.exec (π.pc code 17) (FpMasked (fun s => s.RIP = (π.pc code 17))) (cvtsd2ssXmmXmmEffect (π.pc code 17) 4 0 2) (Reg.operands [.xmm 0, .xmm 2, .mxcsr] [])) #v[70, 73, 72]
    (.letOp (n := 78) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 79) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 80) (.exec (π.pc code 18) (ForAllInputs (DataRetPre (π.pc code 18))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 79), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 76), (24, 68), (25, 73), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 75), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81) (some ⟨78, by decide⟩))))))))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movapdXmmXmmEffect (π.pc code 0) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 0] []) (.reg (.xmm 1))) #v[23]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movapdXmmXmmEffect (π.pc code 0) 4 1 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 57) (.out (π.pc code 1) (movapdXmmXmmEffect (π.pc code 1) 4 4 0) (EffectPart.reads (.reg (.xmm 4)) [.xmm 0] []) (.reg (.xmm 4))) #v[23]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movapdXmmXmmEffect (π.pc code 1) 4 4 0) (Reg.operands [.xmm 0] [])) #v[23]
    (.letOp (n := 59) (.out (π.pc code 2) (movsdXmmM64Effect (π.pc code 2) 8 3 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.xmm 3)) [] []) (.reg (.xmm 3))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (ForAllInputs (DataLoadPre (π.pc code 2) (fun s => AddrMode.addr (.rip (π.rel32 code 0)) s ((π.pc code 2) + BitVec.ofNat 64 8)) 8)) (movsdXmmM64Effect (π.pc code 2) 8 3 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (mulsdXmmXmmEffect (π.pc code 3) 4 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[55, 23, 39]
    (.letOp (n := 62) (.out (π.pc code 3) (mulsdXmmXmmEffect (π.pc code 3) 4 1 0) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.xmm 1))) #v[55, 23, 39]
    (.letOp (n := 63) (.exec (π.pc code 3) (FpMasked (fun s => s.RIP = (π.pc code 3))) (mulsdXmmXmmEffect (π.pc code 3) 4 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[55, 23, 39]
    (.letOp (n := 64) (.out (π.pc code 4) (mulsdXmmXmmEffect (π.pc code 4) 4 4 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 4, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[57, 62, 61]
    (.letOp (n := 65) (.out (π.pc code 4) (mulsdXmmXmmEffect (π.pc code 4) 4 4 1) (EffectPart.reads (.reg (.xmm 4)) [.xmm 4, .xmm 1, .mxcsr] []) (.reg (.xmm 4))) #v[57, 62, 61]
    (.letOp (n := 66) (.exec (π.pc code 4) (FpMasked (fun s => s.RIP = (π.pc code 4))) (mulsdXmmXmmEffect (π.pc code 4) 4 4 1) (Reg.operands [.xmm 4, .xmm 1, .mxcsr] [])) #v[57, 62, 61]
    (.letOp (n := 67) (.out (π.pc code 5) (movapdXmmXmmEffect (π.pc code 5) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 1] []) (.reg (.xmm 2))) #v[62]
    (.letOp (n := 68) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movapdXmmXmmEffect (π.pc code 5) 4 2 1) (Reg.operands [.xmm 1] [])) #v[62]
    (.letOp (n := 69) (.out (π.pc code 6) (mulsdXmmXmmEffect (π.pc code 6) 4 2 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[67, 62, 64]
    (.letOp (n := 70) (.out (π.pc code 6) (mulsdXmmXmmEffect (π.pc code 6) 4 2 1) (EffectPart.reads (.reg (.xmm 2)) [.xmm 2, .xmm 1, .mxcsr] []) (.reg (.xmm 2))) #v[67, 62, 64]
    (.letOp (n := 71) (.exec (π.pc code 6) (FpMasked (fun s => s.RIP = (π.pc code 6))) (mulsdXmmXmmEffect (π.pc code 6) 4 2 1) (Reg.operands [.xmm 2, .xmm 1, .mxcsr] [])) #v[67, 62, 64]
    (.letOp (n := 72) (.out (π.pc code 7) (mulsdXmmXmmEffect (π.pc code 7) 4 3 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[59, 62, 69]
    (.letOp (n := 73) (.out (π.pc code 7) (mulsdXmmXmmEffect (π.pc code 7) 4 3 1) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .xmm 1, .mxcsr] []) (.reg (.xmm 3))) #v[59, 62, 69]
    (.letOp (n := 74) (.exec (π.pc code 7) (FpMasked (fun s => s.RIP = (π.pc code 7))) (mulsdXmmXmmEffect (π.pc code 7) 4 3 1) (Reg.operands [.xmm 3, .xmm 1, .mxcsr] [])) #v[59, 62, 69]
    (.letOp (n := 75) (.out (π.pc code 8) (mulsdXmmM64Effect (π.pc code 8) 8 1 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[62, 72]
    (.letOp (n := 76) (.out (π.pc code 8) (mulsdXmmM64Effect (π.pc code 8) 8 1 (.rip (π.rel32 code 1))) (EffectPart.reads (.reg (.xmm 1)) [.xmm 1, .mxcsr] []) (.reg (.xmm 1))) #v[62, 72]
    (.letOp (n := 77) (.exec (π.pc code 8) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.rip (π.rel32 code 1)) s ((π.pc code 8) + BitVec.ofNat 64 8)) 8))) (mulsdXmmM64Effect (π.pc code 8) 8 1 (.rip (π.rel32 code 1))) (Reg.operands [.xmm 1, .mxcsr] [])) #v[62, 72]
    (.letOp (n := 78) (.out (π.pc code 9) (subsdXmmM64Effect (π.pc code 9) 8 3 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.mxcsr)) [.xmm 3, .mxcsr] []) (.reg (.mxcsr))) #v[73, 75]
    (.letOp (n := 79) (.out (π.pc code 9) (subsdXmmM64Effect (π.pc code 9) 8 3 (.rip (π.rel32 code 2))) (EffectPart.reads (.reg (.xmm 3)) [.xmm 3, .mxcsr] []) (.reg (.xmm 3))) #v[73, 75]
    (.letOp (n := 80) (.exec (π.pc code 9) (FpMasked (ForAllInputs (DataLoadPre (π.pc code 9) (fun s => AddrMode.addr (.rip (π.rel32 code 2)) s ((π.pc code 9) + BitVec.ofNat 64 8)) 8))) (subsdXmmM64Effect (π.pc code 9) 8 3 (.rip (π.rel32 code 2))) (Reg.operands [.xmm 3, .mxcsr] [])) #v[73, 75]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 76), (25, 70), (26, 79), (27, 65), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 78), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 81⟩)))))))))))))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__sindf", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40e953 : Nat := 0
noncomputable abbrev block_0x40e987 : Nat := 1

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 2 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 2 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__sindf
