/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__stdout_write

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x8D, 0x05, 0x00, 0x00, 0x00, 0x00, 0x49, 0x89, 0xF8, 0x49, 0x89, 0xF1, 0x49, 0x89, 0xD2,
    0x48, 0x83, 0xEC, 0x18, 0x48, 0x89, 0x47, 0x48, 0xF6, 0x07, 0x40, 0x75, 0x25, 0x48, 0x63, 0x7F,
    0x78, 0x48, 0x8D, 0x54, 0x24, 0x08, 0xB8, 0x10, 0x00, 0x00, 0x00, 0xBE, 0x13, 0x54, 0x00, 0x00,
    0x0F, 0x05, 0x48, 0x85, 0xC0, 0x74, 0x0B, 0x41, 0xC7, 0x80, 0x90, 0x00, 0x00, 0x00, 0xFF, 0xFF,
    0xFF, 0xFF, 0x4C, 0x89, 0xD2, 0x4C, 0x89, 0xCE, 0x4C, 0x89, 0xC7, 0xE8, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x83, 0xC4, 0x18, 0xC3]
  instrs := [(0x0, 7), (0x7, 3), (0xa, 3), (0xd, 3), (0x10, 4), (0x14, 4), (0x18, 3), (0x1b, 2),
    (0x1d, 4), (0x21, 5), (0x26, 5), (0x2b, 5), (0x30, 2), (0x32, 3), (0x35, 2), (0x37, 11),
    (0x42, 3), (0x45, 3), (0x48, 3), (0x4b, 5), (0x50, 4), (0x54, 1)]
  relocs := [⟨0x3, .pc32, "__stdio_write", (-4)⟩, ⟨0x4c, .plt32, "__stdio_write", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x7 (.node 0xd (.node 0x1b (.node 0x37 .nil .nil) .nil) (.node 0x2b
    (.node 0x4b .nil .nil) .nil)) (.node 0x14 (.node 0x21 (.node 0x45 .nil .nil) .nil) (.node 0x32
    (.node 0x54 .nil .nil) .nil))) (.node 0xa (.node 0x10 (.node 0x1d (.node 0x42 .nil .nil) .nil)
    (.node 0x30 (.node 0x50 .nil .nil) .nil)) (.node 0x18 (.node 0x26 (.node 0x48 .nil .nil) .nil)
    (.node 0x35 .nil .nil))))
  firsts := (.node 0x0 (.node 0x8 (.node 0xd .nil .nil) (.node 0x10 .nil .nil)) (.node 0xc
    (.node 0xf .nil .nil) (.node 0x14 .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 1, 2, 1] (.node [2, 2, 2, 2] (.node [2, 1] .nil .nil)
    (.node [2, 2, 2, 3] .nil .nil)) (.node [0] (.node [1] .nil .nil) (.node [2, 3] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f0fe (.node 0x6c00807fc0f7b8 (.node 0x6c00807fc0f73b .nil .nil)
    (.node 0x6c00807fc0f73b .nil .nil)) (.node 0x6c00807fc0f7fd (.node 0x6c00807fc0f73b .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b6 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 20) (addR64Imm8Effect (π.pc code 20) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 20) (fun s => s.RIP = (π.pc code 20)) (addR64Imm8Effect (π.pc code 20) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 21) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 21) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 21) (ForAllInputs (DataRetPre (π.pc code 21))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 16) (movR64R64Effect (π.pc code 16) 2 10) (EffectPart.reads (.reg (.gpr 2)) [.gpr 10] []) (.reg (.gpr 2))) #v[10]
    (.letOp (n := 56) (.exec (π.pc code 16) (fun s => s.RIP = (π.pc code 16)) (movR64R64Effect (π.pc code 16) 2 10) (Reg.operands [.gpr 10] [])) #v[10]
    (.letOp (n := 57) (.out (π.pc code 17) (movR64R64Effect (π.pc code 17) 6 9) (EffectPart.reads (.reg (.gpr 6)) [.gpr 9] []) (.reg (.gpr 6))) #v[9]
    (.letOp (n := 58) (.exec (π.pc code 17) (fun s => s.RIP = (π.pc code 17)) (movR64R64Effect (π.pc code 17) 6 9) (Reg.operands [.gpr 9] [])) #v[9]
    (.letOp (n := 59) (.out (π.pc code 18) (movR64R64Effect (π.pc code 18) 7 8) (EffectPart.reads (.reg (.gpr 7)) [.gpr 8] []) (.reg (.gpr 7))) #v[8]
    (.letOp (n := 60) (.exec (π.pc code 18) (fun s => s.RIP = (π.pc code 18)) (movR64R64Effect (π.pc code 18) 7 8) (Reg.operands [.gpr 8] [])) #v[8]
    (.letOp (n := 61) (.out (π.pc code 19) (callEffect (fun _ => (π.sym "__stdio_write")) (π.pc code 20)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 62) (.exec (π.pc code 19) (ForAllInputs (DataPushPre (π.pc code 19))) (callEffect (fun _ => (π.sym "__stdio_write")) (π.pc code 20)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 63) (.const ⟨64, π.pc code 20⟩) #v[]
    (.terminate (.call ⟨.fn "__stdio_write", RegMap.args [(0, 0), (1, 1), (2, 55), (3, 3), (4, 61), (5, 5), (6, 57), (7, 59), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 64⟩ { target := .local 6, kept := #v[], arity := rfl, guard := some (Fin.last 63) }))))))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 15) (ForAllInputs (DataStorePre (π.pc code 15) (fun s => AddrMode.addr (.base 8 (.d32 0x90)) s ((π.pc code 15) + BitVec.ofNat 64 11)) 4)) (movM32Imm32Effect (π.pc code 15) 11 (.base 8 (.d32 0x90)) 0xffffffff) (Reg.operands [.gpr 8] [])) #v[8]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 56⟩))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (testR64R64Effect (π.pc code 13) 0 0) (EffectPart.reads (.flag .ZF) [.gpr 0, .gpr 0] []) (.flag .ZF)) #v[0, 0]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (testR64R64Effect (π.pc code 13) 0 0) (Reg.operands [.gpr 0, .gpr 0] [])) #v[0, 0]
    (.letOp (n := 57) (.pure (condOp 4)) #v[55]
    (.terminate (.condBr (Fin.last 57) ⟨.local 5, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 1), (3, 3), (4, 4), (5, 5), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (19, 55), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩))))

@[cfg_block] noncomputable def b2 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 2)) 55⟩ { target := .local 3, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movsxdR64M32Effect (π.pc code 8) 4 7 (.base 7 (.d8 0x78))) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 8) (ForAllInputs (DataLoadPre (π.pc code 8) (fun s => AddrMode.addr (.base 7 (.d8 0x78)) s ((π.pc code 8) + BitVec.ofNat 64 4)) 4)) (movsxdR64M32Effect (π.pc code 8) 4 7 (.base 7 (.d8 0x78))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 9) (leaR64Effect (π.pc code 9) 2 (.sib 4 none 0 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 4] []) (.reg (.gpr 2))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (leaR64Effect (π.pc code 9) 2 (.sib 4 none 0 (.d8 0x8))) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.out (π.pc code 10) (movR32Imm32Effect (π.pc code 10) 5 0 0x10) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (movR32Imm32Effect (π.pc code 10) 5 0 0x10) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 11) (movR32Imm32Effect (π.pc code 11) 5 6 0x5413) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (movR32Imm32Effect (π.pc code 11) 5 6 0x5413) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 61), (7, 55), (8, 8), (9, 9), (10, 10), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 63⟩)))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (leaR64Effect (π.pc code 0) 0 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (leaR64Effect (π.pc code 0) 0 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64R64Effect (π.pc code 1) 8 7) (EffectPart.reads (.reg (.gpr 8)) [.gpr 7] []) (.reg (.gpr 8))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR64R64Effect (π.pc code 1) 8 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64R64Effect (π.pc code 2) 9 6) (EffectPart.reads (.reg (.gpr 9)) [.gpr 6] []) (.reg (.gpr 9))) #v[6]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64R64Effect (π.pc code 2) 9 6) (Reg.operands [.gpr 6] [])) #v[6]
    (.letOp (n := 61) (.out (π.pc code 3) (movR64R64Effect (π.pc code 3) 10 2) (EffectPart.reads (.reg (.gpr 10)) [.gpr 2] []) (.reg (.gpr 10))) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movR64R64Effect (π.pc code 3) 10 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 63) (.out (π.pc code 4) (subR64Imm8Effect (π.pc code 4) 4 0x18) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (subR64Imm8Effect (π.pc code 4) 4 0x18) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 65) (.exec (π.pc code 5) (ForAllInputs (DataStorePre (π.pc code 5) (fun s => AddrMode.addr (.base 7 (.d8 0x48)) s ((π.pc code 5) + BitVec.ofNat 64 4)) 8)) (movM64R64Effect (π.pc code 5) 0 (.base 7 (.d8 0x48))) (Reg.operands [.gpr 0, .gpr 7] [])) #v[55, 7]
    (.letOp (n := 66) (.out (π.pc code 6) (testM8Imm8Effect (π.pc code 6) 3 (.base 7 .none) 0x40) (EffectPart.reads (.flag .ZF) [.gpr 7] []) (.flag .ZF)) #v[7]
    (.letOp (n := 67) (.exec (π.pc code 6) (ForAllInputs (DataLoadPre (π.pc code 6) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 6) + BitVec.ofNat 64 3)) 1)) (testM8Imm8Effect (π.pc code 6) 3 (.base 7 .none) 0x40) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 68) (.pure (condOp 5)) #v[66]
    (.terminate (.condBr (Fin.last 68) ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 57), (9, 59), (10, 61), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩ ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 63), (5, 5), (6, 6), (7, 7), (8, 57), (9, 59), (10, 61), (12, 12), (13, 13), (14, 14), (15, 15), (19, 66), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__stdout_write", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40f10a : Nat := 0
noncomputable abbrev block_0x40f127 : Nat := 1
noncomputable abbrev block_0x40f13a : Nat := 2
noncomputable abbrev block_0x40f13c : Nat := 3
noncomputable abbrev block_0x40f141 : Nat := 4
noncomputable abbrev block_0x40f14c : Nat := 5
noncomputable abbrev block_0x40f15a : Nat := 6

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 7 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 7 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__stdout_write
