/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movq
import X86Proofs.Lift.Generated.Footprints.Movups
import X86Proofs.Lift.Generated.Footprints.Or
import X86Proofs.Lift.Generated.Footprints.Punpcklqdq
import X86Proofs.Lift.Generated.Footprints.Pxor
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__towrite

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x8B, 0x97, 0x88, 0x00, 0x00, 0x00, 0x8D, 0x42, 0xFF, 0x09, 0xD0, 0x89, 0x87, 0x88, 0x00, 0x00,
    0x00, 0x8B, 0x07, 0xA8, 0x08, 0x75, 0x2C, 0x48, 0x8B, 0x47, 0x58, 0x48, 0x8B, 0x4F, 0x60, 0x66,
    0x0F, 0xEF, 0xC0, 0x0F, 0x11, 0x47, 0x08, 0x48, 0x01, 0xC1, 0x66, 0x48, 0x0F, 0x6E, 0xC8, 0x48,
    0x89, 0x47, 0x38, 0x31, 0xC0, 0x66, 0x48, 0x0F, 0x6E, 0xC1, 0x66, 0x0F, 0x6C, 0xC1, 0x0F, 0x11,
    0x47, 0x20, 0xC3, 0x83, 0xC8, 0x20, 0x89, 0x07, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0xC3]
  instrs := [(0x0, 6), (0x6, 3), (0x9, 2), (0xb, 6), (0x11, 2), (0x13, 2), (0x15, 2), (0x17, 4),
    (0x1b, 4), (0x1f, 4), (0x23, 4), (0x27, 3), (0x2a, 5), (0x2f, 4), (0x33, 2), (0x35, 5),
    (0x3a, 4), (0x3e, 4), (0x42, 1), (0x43, 3), (0x46, 2), (0x48, 5), (0x4d, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x6 (.node 0xb (.node 0x17 (.node 0x35 .nil .nil) .nil) (.node 0x27
    (.node 0x43 .nil .nil) .nil)) (.node 0x13 (.node 0x1f (.node 0x3e .nil .nil) .nil) (.node 0x2f
    (.node 0x48 .nil .nil) .nil))) (.node 0x9 (.node 0x11 (.node 0x1b (.node 0x3a .nil .nil) .nil)
    (.node 0x2a (.node 0x46 .nil .nil) .nil)) (.node 0x15 (.node 0x23 (.node 0x42 .nil .nil) .nil)
    (.node 0x33 (.node 0x4d .nil .nil) .nil))))
  firsts := (.node 0x0 (.node 0x7 .nil .nil) (.node 0x13 .nil .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 1, 2, 2, 1] (.node [2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 1, 3] .nil .nil)
    (.node [2, 1, 2, 3] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffa (.node 0x6dff81fec0fffc .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 19) (orR32Imm8Effect (π.pc code 19) 3 0 0x20) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 19) (fun s => s.RIP = (π.pc code 19)) (orR32Imm8Effect (π.pc code 19) 3 0 0x20) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.exec (π.pc code 20) (ForAllInputs (DataStorePre (π.pc code 20) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 20) + BitVec.ofNat 64 2)) 4)) (movM32R32LowEffect (π.pc code 20) 0 (.base 7 .none)) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 58) (.out (π.pc code 21) (movR32Imm32Effect (π.pc code 21) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 59) (.exec (π.pc code 21) (fun s => s.RIP = (π.pc code 21)) (movR32Imm32Effect (π.pc code 21) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 60) (.out (π.pc code 22) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 61) (.out (π.pc code 22) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 22) (ForAllInputs (DataRetPre (π.pc code 22))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 58), (1, 1), (2, 2), (3, 3), (4, 61), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63) (some ⟨60, by decide⟩))))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (movR64M64Effect (π.pc code 7) 0 (.base 7 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 7) (ForAllInputs (DataLoadPre (π.pc code 7) (fun s => AddrMode.addr (.base 7 (.d8 0x58)) s ((π.pc code 7) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 7) 0 (.base 7 (.d8 0x58))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 8) (movR64M64Effect (π.pc code 8) 1 (.base 7 (.d8 0x60))) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7] []) (.reg (.gpr 1))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 7 (.d8 0x60)) s ((π.pc code 8) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 8) 1 (.base 7 (.d8 0x60))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 9) (pxorXmmXmmEffect (π.pc code 9) 4 0 0) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 0] []) (.reg (.xmm 0))) #v[23, 23]
    (.letOp (n := 60) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (pxorXmmXmmEffect (π.pc code 9) 4 0 0) (Reg.operands [.xmm 0, .xmm 0] [])) #v[23, 23]
    (.letOp (n := 61) (.exec (π.pc code 10) (ForAllInputs (DataStorePre (π.pc code 10) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 10) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 10) 4 0 (.base 7 (.d8 0x8))) (Reg.operands [.xmm 0, .gpr 7] [])) #v[59, 7]
    (.letOp (n := 62) (.out (π.pc code 11) (addR64R64Effect (π.pc code 11) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[57, 55]
    (.letOp (n := 63) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (addR64R64Effect (π.pc code 11) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[57, 55]
    (.letOp (n := 64) (.out (π.pc code 12) (movqXmmR64Effect (π.pc code 12) 5 1 0) (EffectPart.reads (.reg (.xmm 1)) [.gpr 0] []) (.reg (.xmm 1))) #v[55]
    (.letOp (n := 65) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (movqXmmR64Effect (π.pc code 12) 5 1 0) (Reg.operands [.gpr 0] [])) #v[55]
    (.letOp (n := 66) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.base 7 (.d8 0x38)) s ((π.pc code 13) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 13) 0 (.base 7 (.d8 0x38))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 67) (.out (π.pc code 14) (xorR32R32Effect (π.pc code 14) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (xorR32R32Effect (π.pc code 14) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 69) (.out (π.pc code 15) (movqXmmR64Effect (π.pc code 15) 5 0 1) (EffectPart.reads (.reg (.xmm 0)) [.gpr 1] []) (.reg (.xmm 0))) #v[62]
    (.letOp (n := 70) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movqXmmR64Effect (π.pc code 15) 5 0 1) (Reg.operands [.gpr 1] [])) #v[62]
    (.letOp (n := 71) (.out (π.pc code 16) (punpcklqdqXmmXmmEffect (π.pc code 16) 4 0 1) (EffectPart.reads (.reg (.xmm 0)) [.xmm 0, .xmm 1] []) (.reg (.xmm 0))) #v[69, 64]
    (.letOp (n := 72) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (punpcklqdqXmmXmmEffect (π.pc code 16) 4 0 1) (Reg.operands [.xmm 0, .xmm 1] [])) #v[69, 64]
    (.letOp (n := 73) (.exec (π.pc code 17) (ForAllInputs (DataStorePre (π.pc code 17) (fun s => AddrMode.addr (.base 7 (.d8 0x20)) s ((π.pc code 17) + BitVec.ofNat 64 4)) 16)) (movupsM128XmmEffect (π.pc code 17) 4 0 (.base 7 (.d8 0x20))) (Reg.operands [.xmm 0, .gpr 7] [])) #v[71, 7]
    (.letOp (n := 74) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 75) (.out (π.pc code 18) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 76) (.exec (π.pc code 18) (ForAllInputs (DataRetPre (π.pc code 18))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 67), (1, 62), (2, 2), (3, 3), (4, 75), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 71), (24, 64), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 77) (some ⟨74, by decide⟩))))))))))))))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32M32LowEffect (π.pc code 0) 2 (.base 7 (.d32 0x88))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.base 7 (.d32 0x88)) s ((π.pc code 0) + BitVec.ofNat 64 6)) 4)) (movR32M32LowEffect (π.pc code 0) 2 (.base 7 (.d32 0x88))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (leaR32Effect (π.pc code 1) 3 0 (.base 2 (.d8 0xff))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 2] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (leaR32Effect (π.pc code 1) 3 0 (.base 2 (.d8 0xff))) (Reg.operands [.gpr 2] [])) #v[55]
    (.letOp (n := 59) (.out (π.pc code 2) (orR32R32Effect (π.pc code 2) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (orR32R32Effect (π.pc code 2) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 61) (.exec (π.pc code 3) (ForAllInputs (DataStorePre (π.pc code 3) (fun s => AddrMode.addr (.base 7 (.d32 0x88)) s ((π.pc code 3) + BitVec.ofNat 64 6)) 4)) (movM32R32LowEffect (π.pc code 3) 0 (.base 7 (.d32 0x88))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[59, 7]
    (.letOp (n := 62) (.out (π.pc code 4) (movR32M32LowEffect (π.pc code 4) 0 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 63) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 4) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 4) 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 64) (.out (π.pc code 5) (testAlImm8Effect (π.pc code 5) 0x8) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[62]
    (.letOp (n := 65) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (testAlImm8Effect (π.pc code 5) 0x8) (Reg.operands [.gpr 0] [])) #v[62]
    (.letOp (n := 66) (.pure (condOp 5)) #v[64]
    (.terminate (.condBr (Fin.last 66) ⟨.local 2, RegMap.args [(0, 62), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩ ⟨.local 1, RegMap.args [(0, 62), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 64), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__towrite", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40f1cb : Nat := 0
noncomputable abbrev block_0x40f1e2 : Nat := 1
noncomputable abbrev block_0x40f20e : Nat := 2

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__towrite
