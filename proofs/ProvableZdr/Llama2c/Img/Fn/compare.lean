/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Comiss
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movss
import X86Proofs.Lift.Generated.Footprints.Setcc
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.compare

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0xF3, 0x0F, 0x10, 0x07, 0xF3, 0x0F, 0x10, 0x0E, 0xB8, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x2F, 0xC1,
    0x77, 0x08, 0x31, 0xC0, 0x0F, 0x2F, 0xC8, 0x0F, 0x97, 0xC0, 0xC3]
  instrs := [(0x0, 4), (0x4, 4), (0x8, 5), (0xd, 3), (0x10, 2), (0x12, 2), (0x14, 3), (0x17, 3),
    (0x1a, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xd (.node 0x17 .nil .nil) .nil) (.node 0x12 .nil .nil))
    (.node 0x8 (.node 0x10 (.node 0x1a .nil .nil) .nil) (.node 0x14 .nil .nil)))
  firsts := (.node 0x0 (.node 0x5 .nil .nil) (.node 0x8 .nil .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 4, 1] (.node [2, 4, 2] .nil .nil) (.node [3] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81fe40fffe (.node 0x6dff81ffc0fffe .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 8) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 8) (ForAllInputs (DataRetPre (π.pc code 8))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 5) (xorR32R32Effect (π.pc code 5) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (xorR32R32Effect (π.pc code 5) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 6) (comissXmmXmmEffect (π.pc code 6) 3 1 0) (EffectPart.reads (.reg (.mxcsr)) [.xmm 1, .xmm 0, .mxcsr] []) (.reg (.mxcsr))) #v[24, 23, 39]
    (.letOp (n := 58) (.out (π.pc code 6) (comissXmmXmmEffect (π.pc code 6) 3 1 0) (EffectPart.reads (.flag .CF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .CF)) #v[24, 23, 39]
    (.letOp (n := 59) (.out (π.pc code 6) (comissXmmXmmEffect (π.pc code 6) 3 1 0) (EffectPart.reads (.flag .ZF) [.xmm 1, .xmm 0, .mxcsr] []) (.flag .ZF)) #v[24, 23, 39]
    (.letOp (n := 60) (.exec (π.pc code 6) (FpMasked (fun s => s.RIP = (π.pc code 6))) (comissXmmXmmEffect (π.pc code 6) 3 1 0) (Reg.operands [.xmm 1, .xmm 0, .mxcsr] [])) #v[24, 23, 39]
    (.letOp (n := 61) (.out (π.pc code 7) (atFlags (condHolds 7) (setccR8Effect (π.pc code 7) 3 0)) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF]) (.reg (.gpr 0))) #v[55, 58, 59]
    (.letOp (n := 62) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (atFlags (condHolds 7) (setccR8Effect (π.pc code 7) 3 0)) (Reg.operands [.gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.CF, .ZF])) #v[55, 58, 59]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 61), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 58), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 57), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movssXmmM32Effect (π.pc code 0) 4 0 (.base 7 .none)) (EffectPart.reads (.reg (.xmm 0)) [.gpr 7] []) (.reg (.xmm 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 0) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 0) 4 0 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (movssXmmM32Effect (π.pc code 1) 4 1 (.base 6 .none)) (EffectPart.reads (.reg (.xmm 1)) [.gpr 6] []) (.reg (.xmm 1))) #v[6]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataLoadPre (π.pc code 1) (fun s => AddrMode.addr (.base 6 .none) s ((π.pc code 1) + BitVec.ofNat 64 4)) 4)) (movssXmmM32Effect (π.pc code 1) 4 1 (.base 6 .none)) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 59) (.out (π.pc code 2) (movR32Imm32Effect (π.pc code 2) 5 0 0xffffffff) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR32Imm32Effect (π.pc code 2) 5 0 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (comissXmmXmmEffect (π.pc code 3) 3 0 1) (EffectPart.reads (.reg (.mxcsr)) [.xmm 0, .xmm 1, .mxcsr] []) (.reg (.mxcsr))) #v[55, 57, 39]
    (.letOp (n := 62) (.out (π.pc code 3) (comissXmmXmmEffect (π.pc code 3) 3 0 1) (EffectPart.reads (.flag .CF) [.xmm 0, .xmm 1, .mxcsr] []) (.flag .CF)) #v[55, 57, 39]
    (.letOp (n := 63) (.out (π.pc code 3) (comissXmmXmmEffect (π.pc code 3) 3 0 1) (EffectPart.reads (.flag .ZF) [.xmm 0, .xmm 1, .mxcsr] []) (.flag .ZF)) #v[55, 57, 39]
    (.letOp (n := 64) (.exec (π.pc code 3) (FpMasked (fun s => s.RIP = (π.pc code 3))) (comissXmmXmmEffect (π.pc code 3) 3 0 1) (Reg.operands [.xmm 0, .xmm 1, .mxcsr] [])) #v[55, 57, 39]
    (.letOp (n := 65) (.pure (condOp 7)) #v[62, 63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 2, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 1, RegMap.args [(0, 59), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 62), (19, 63), (22, 22), (23, 55), (24, 57), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 61), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"compare", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x401540 : Nat := 0
noncomputable abbrev block_0x401552 : Nat := 1
noncomputable abbrev block_0x40155a : Nat := 2

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.compare
