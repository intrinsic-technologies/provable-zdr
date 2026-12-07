/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xchg
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__unlockfile

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x89, 0xFA, 0x31, 0xC0, 0x48, 0x8D, 0xBF, 0x8C, 0x00, 0x00, 0x00, 0x87, 0x82, 0x8C, 0x00,
    0x00, 0x00, 0xA9, 0x00, 0x00, 0x00, 0x40, 0x74, 0x1B, 0x41, 0xB8, 0xCA, 0x00, 0x00, 0x00, 0xBE,
    0x81, 0x00, 0x00, 0x00, 0xBA, 0x01, 0x00, 0x00, 0x00, 0x4C, 0x89, 0xC0, 0x0F, 0x05, 0x48, 0x83,
    0xF8, 0xDA, 0x74, 0x01, 0xC3, 0x4C, 0x89, 0xC0, 0xBE, 0x01, 0x00, 0x00, 0x00, 0x0F, 0x05, 0xC3]
  instrs := [(0x0, 3), (0x3, 2), (0x5, 7), (0xc, 6), (0x12, 5), (0x17, 2), (0x19, 6), (0x1f, 5),
    (0x24, 5), (0x29, 3), (0x2c, 2), (0x2e, 4), (0x32, 2), (0x34, 1), (0x35, 3), (0x38, 5),
    (0x3d, 2), (0x3f, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0xc (.node 0x1f (.node 0x38 .nil .nil) .nil)
    (.node 0x2e .nil .nil)) (.node 0x17 (.node 0x29 (.node 0x3f .nil .nil) .nil)
    (.node 0x34 .nil .nil))) (.node 0x5 (.node 0x12 (.node 0x24 (.node 0x3d .nil .nil) .nil)
    (.node 0x32 .nil .nil)) (.node 0x19 (.node 0x2c .nil .nil) (.node 0x35 .nil .nil))))
  firsts := (.node 0x0 (.node 0x6 (.node 0xb (.node 0x11 .nil .nil) .nil) (.node 0xe .nil .nil))
    (.node 0xa (.node 0xd .nil .nil) (.node 0x10 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 1] (.node [2, 2, 2, 2] (.node [2, 1] (.node [3] .nil .nil) .nil)
    (.node [2, 2] .nil .nil)) (.node [0] (.node [3] .nil .nil) (.node [0] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0f6b8 (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0ffff .nil .nil) .nil) (.node 0x6dff81ffc0f7bc .nil .nil))
    (.node 0x6dff81ffc0f7fd (.node 0x6dff81ffc0ffff .nil .nil) (.node 0x6dff81ffc0f7fd .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b7 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 17) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 17) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 17) (ForAllInputs (DataRetPre (π.pc code 17))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b6 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 6)) 55⟩ { target := .local 7, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (movR64R64Effect (π.pc code 14) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[8]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (movR64R64Effect (π.pc code 14) 0 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 57) (.out (π.pc code 15) (movR32Imm32Effect (π.pc code 15) 5 6 0x1) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 15) (fun s => s.RIP = (π.pc code 15)) (movR32Imm32Effect (π.pc code 15) 5 6 0x1) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 6, RegMap.args [(0, 55), (2, 2), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59⟩)))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 13) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 13) (ForAllInputs (DataRetPre (π.pc code 13))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (cmpR64Imm8Effect (π.pc code 11) 0 0xda) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR64Imm8Effect (π.pc code 11) 0 0xda) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 2)) 55⟩ { target := .local 3, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 6) (movR32Imm32Effect (π.pc code 6) 6 8 0xca) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR32Imm32Effect (π.pc code 6) 6 8 0xca) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 7) (movR32Imm32Effect (π.pc code 7) 5 6 0x81) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (movR32Imm32Effect (π.pc code 7) 5 6 0x81) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 8) (movR32Imm32Effect (π.pc code 8) 5 2 0x1) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR32Imm32Effect (π.pc code 8) 5 2 0x1) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 0 8) (EffectPart.reads (.reg (.gpr 0)) [.gpr 8] []) (.reg (.gpr 0))) #v[55]
    (.letOp (n := 62) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 0 8) (Reg.operands [.gpr 8] [])) #v[55]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 61), (2, 59), (3, 3), (4, 4), (5, 5), (6, 57), (7, 7), (8, 55), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 2 7) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 2 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (xorR32R32Effect (π.pc code 1) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (xorR32R32Effect (π.pc code 1) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (leaR64Effect (π.pc code 2) 7 (.base 7 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (leaR64Effect (π.pc code 2) 7 (.base 7 (.d32 0x8c))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 61) (.out (π.pc code 3) (xchgMREffect (π.pc code 3) 6 32 0 (.base 2 (.d32 0x8c))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[57, 55]
    (.letOp (n := 62) (.exec (π.pc code 3) (ForAllInputs (DataLockedRmwPre (π.pc code 3) (fun s => AddrMode.addr (.base 2 (.d32 0x8c)) s ((π.pc code 3) + BitVec.ofNat 64 6)) 4)) (xchgMREffect (π.pc code 3) 6 32 0 (.base 2 (.d32 0x8c))) (Reg.operands [.gpr 0, .gpr 2] [])) #v[57, 55]
    (.letOp (n := 63) (.out (π.pc code 4) (testEaxImm32Effect (π.pc code 4) 0x40000000) (EffectPart.reads (.flag .ZF) [.gpr 0] []) (.flag .ZF)) #v[61]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (testEaxImm32Effect (π.pc code 4) 0x40000000) (Reg.operands [.gpr 0] [])) #v[61]
    (.letOp (n := 65) (.pure (condOp 4)) #v[63]
    (.terminate (.condBr (Fin.last 65) ⟨.local 4, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩ ⟨.local 1, RegMap.args [(0, 61), (1, 1), (2, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 59), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 66⟩))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) (.node (b7 π) .nil .nil) .nil) (.node
    (b5 π) .nil .nil)) (.node (b2 π) (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__unlockfile", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40ee57 : Nat := 0
noncomputable abbrev block_0x40ee70 : Nat := 1
noncomputable abbrev block_0x40ee83 : Nat := 2
noncomputable abbrev block_0x40ee85 : Nat := 3
noncomputable abbrev block_0x40ee8b : Nat := 4
noncomputable abbrev block_0x40ee8c : Nat := 5
noncomputable abbrev block_0x40ee94 : Nat := 6
noncomputable abbrev block_0x40ee96 : Nat := 7

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 8 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 8 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__unlockfile
