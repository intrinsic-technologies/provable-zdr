/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Movzx
import X86Proofs.Lift.Generated.Footprints.Nop
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.strcmp

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x31, 0xC0, 0x66, 0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x66, 0x66, 0x2E,
    0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x0F, 0xB6, 0x0C, 0x07, 0x0F, 0xB6, 0x14, 0x06, 0x38, 0xD1, 0x75, 0x0C, 0x48, 0x83, 0xC0, 0x01,
    0x84, 0xD2, 0x75, 0xEC, 0x31, 0xC0, 0xEB, 0x03, 0x0F, 0xB6, 0xC1, 0x29, 0xD0, 0xC3]
  instrs := [(0x0, 2), (0x2, 11), (0xd, 11), (0x18, 8), (0x20, 4), (0x24, 4), (0x28, 2), (0x2a, 2),
    (0x2c, 4), (0x30, 2), (0x32, 2), (0x34, 2), (0x36, 2), (0x38, 3), (0x3b, 2), (0x3d, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0x18 (.node 0x2a (.node 0x3d .nil .nil) .nil)
    (.node 0x34 .nil .nil)) (.node 0x24 (.node 0x30 .nil .nil) (.node 0x38 .nil .nil))) (.node 0xd
    (.node 0x20 (.node 0x2c .nil .nil) (.node 0x36 .nil .nil)) (.node 0x28 (.node 0x32 .nil .nil)
    (.node 0x3b .nil .nil))))
  firsts := (.node 0x0 (.node 0x4 (.node 0xb .nil .nil) (.node 0xe .nil .nil)) (.node 0x8
    (.node 0xd .nil .nil) .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 1, 1, 1] (.node [2, 2, 2, 1] (.node [2, 0] .nil .nil) (.node [2, 3] .nil .nil))
    (.node [2, 2, 1] (.node [2] .nil .nil) .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fff8 (.node 0x6dff81ffc0fff9 (.node 0x6dff81ffc0fffe .nil .nil)
    (.node 0x6dff81ffc0ffff .nil .nil)) (.node 0x6dff81ffc0ffff
    (.node 0x6dff81ffc0fffe .nil .nil) .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b5 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 14) (subR32R32Effect (π.pc code 14) 2 0 2) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 2] []) (.reg (.gpr 0))) #v[0, 2]
    (.letOp (n := 56) (.exec (π.pc code 14) (fun s => s.RIP = (π.pc code 14)) (subR32R32Effect (π.pc code 14) 2 0 2) (Reg.operands [.gpr 0, .gpr 2] [])) #v[0, 2]
    (.letOp (n := 57) (.out (π.pc code 15) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 58) (.out (π.pc code 15) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 59) (.exec (π.pc code 15) (ForAllInputs (DataRetPre (π.pc code 15))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 13) (movzxR32R8Effect (π.pc code 13) 3 0 1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 1] []) (.reg (.gpr 0))) #v[1]
    (.letOp (n := 56) (.exec (π.pc code 13) (fun s => s.RIP = (π.pc code 13)) (movzxR32R8Effect (π.pc code 13) 3 0 1) (Reg.operands [.gpr 1] [])) #v[1]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (xorR32R32Effect (π.pc code 11) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (xorR32R32Effect (π.pc code 11) 2 0 0) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (addR64Imm8Effect (π.pc code 8) 0 0x1) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0] []) (.reg (.gpr 0))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (addR64Imm8Effect (π.pc code 8) 0 0x1) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 9) (testR8R8Effect (π.pc code 9) 2 2 2) (EffectPart.reads (.flag .ZF) [.gpr 2, .gpr 2] []) (.flag .ZF)) #v[2, 2]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (testR8R8Effect (π.pc code 9) 2 2 2) (Reg.operands [.gpr 2, .gpr 2] [])) #v[2, 2]
    (.letOp (n := 59) (.pure (condOp 5)) #v[57]
    (.terminate (.condBr (Fin.last 59) ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ ⟨.local 3, RegMap.args [(0, 55), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 57), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (movzxR32M8Effect (π.pc code 4) 4 1 (.sib 7 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 1)) [.gpr 7, .gpr 0] []) (.reg (.gpr 1))) #v[7, 0]
    (.letOp (n := 56) (.exec (π.pc code 4) (ForAllInputs (DataLoadPre (π.pc code 4) (fun s => AddrMode.addr (.sib 7 (some 0) 0 .none) s ((π.pc code 4) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 4) 4 1 (.sib 7 (some 0) 0 .none)) (Reg.operands [.gpr 7, .gpr 0] [])) #v[7, 0]
    (.letOp (n := 57) (.out (π.pc code 5) (movzxR32M8Effect (π.pc code 5) 4 2 (.sib 6 (some 0) 0 .none)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 6, .gpr 0] []) (.reg (.gpr 2))) #v[6, 0]
    (.letOp (n := 58) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.sib 6 (some 0) 0 .none) s ((π.pc code 5) + BitVec.ofNat 64 4)) 1)) (movzxR32M8Effect (π.pc code 5) 4 2 (.sib 6 (some 0) 0 .none)) (Reg.operands [.gpr 6, .gpr 0] [])) #v[6, 0]
    (.letOp (n := 59) (.out (π.pc code 6) (cmpR8R8Effect (π.pc code 6) 2 1 2) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 2] []) (.flag .ZF)) #v[55, 57]
    (.letOp (n := 60) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (cmpR8R8Effect (π.pc code 6) 2 1 2) (Reg.operands [.gpr 1, .gpr 2] [])) #v[55, 57]
    (.letOp (n := 61) (.pure (condOp 5)) #v[59]
    (.terminate (.condBr (Fin.last 61) ⟨.local 4, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩ ⟨.local 2, RegMap.args [(0, 0), (1, 55), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 59), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 62⟩))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (xorR32R32Effect (π.pc code 0) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (xorR32R32Effect (π.pc code 0) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (fun _ => nopEffect (π.pc code 1) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 58) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (fun _ => nopEffect (π.pc code 2) 11) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (fun _ => nopEffect (π.pc code 3) 8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 55), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"strcmp", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40c3a0 : Nat := 0
noncomputable abbrev block_0x40c3c0 : Nat := 1
noncomputable abbrev block_0x40c3cc : Nat := 2
noncomputable abbrev block_0x40c3d4 : Nat := 3
noncomputable abbrev block_0x40c3d8 : Nat := 4
noncomputable abbrev block_0x40c3db : Nat := 5

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 6 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 6 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.strcmp
