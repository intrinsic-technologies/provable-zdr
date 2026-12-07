/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Cmov
import X86Proofs.Lift.Generated.Footprints.Cmp
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.MovLoad
import X86Proofs.Lift.Generated.Footprints.MovStore
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__shlim

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x8B, 0x47, 0x08, 0x48, 0x8B, 0x57, 0x58, 0x48, 0x89, 0xB7, 0xC0, 0x00, 0x00, 0x00, 0x48,
    0x29, 0xC2, 0x48, 0x89, 0x97, 0xC8, 0x00, 0x00, 0x00, 0x48, 0x8B, 0x57, 0x10, 0x48, 0x85, 0xF6,
    0x74, 0x10, 0x48, 0x89, 0xD1, 0x48, 0x29, 0xC1, 0x48, 0x01, 0xF0, 0x48, 0x39, 0xF1, 0x48, 0x0F,
    0x4F, 0xD0, 0x48, 0x89, 0x97, 0xB8, 0x00, 0x00, 0x00, 0xC3]
  instrs := [(0x0, 4), (0x4, 4), (0x8, 7), (0xf, 3), (0x12, 7), (0x19, 4), (0x1d, 3), (0x20, 2),
    (0x22, 3), (0x25, 3), (0x28, 3), (0x2b, 3), (0x2e, 4), (0x32, 7), (0x39, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0x4 (.node 0xf (.node 0x20 .nil .nil) (.node 0x2b .nil .nil))
    (.node 0x19 (.node 0x25 .nil .nil) (.node 0x32 .nil .nil))) (.node 0x8 (.node 0x12
    (.node 0x22 .nil .nil) (.node 0x2e .nil .nil)) (.node 0x1d (.node 0x28 .nil .nil)
    (.node 0x39 .nil .nil))))
  firsts := (.node 0x0 (.node 0x8 .nil .nil) (.node 0xd .nil .nil))

noncomputable def sig : FnSig := ⟨0x6dff81ffc0ffff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 1, 2, 1, 2, 2, 1] (.node [2, 2, 2, 4, 2] .nil .nil) (.node [1, 3] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0fffa (.node 0x6dff81ffc0fffd .nil .nil) (.node 0x6dff81ffc0ffff .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.exec (π.pc code 13) (ForAllInputs (DataStorePre (π.pc code 13) (fun s => AddrMode.addr (.base 7 (.d32 0xb8)) s ((π.pc code 13) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 13) 2 (.base 7 (.d32 0xb8))) (Reg.operands [.gpr 2, .gpr 7] [])) #v[2, 7]
    (.letOp (n := 56) (.out (π.pc code 14) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 57) (.out (π.pc code 14) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 14) (ForAllInputs (DataRetPre (π.pc code 14))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 59) (some ⟨56, by decide⟩))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR64R64Effect (π.pc code 8) 1 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 2] []) (.reg (.gpr 1))) #v[2]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR64R64Effect (π.pc code 8) 1 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 57) (.out (π.pc code 9) (subR64R64Effect (π.pc code 9) 1 0) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 0] []) (.reg (.gpr 1))) #v[55, 0]
    (.letOp (n := 58) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (subR64R64Effect (π.pc code 9) 1 0) (Reg.operands [.gpr 1, .gpr 0] [])) #v[55, 0]
    (.letOp (n := 59) (.out (π.pc code 10) (addR64R64Effect (π.pc code 10) 0 6) (EffectPart.reads (.reg (.gpr 0)) [.gpr 0, .gpr 6] []) (.reg (.gpr 0))) #v[0, 6]
    (.letOp (n := 60) (.exec (π.pc code 10) (fun s => s.RIP = (π.pc code 10)) (addR64R64Effect (π.pc code 10) 0 6) (Reg.operands [.gpr 0, .gpr 6] [])) #v[0, 6]
    (.letOp (n := 61) (.out (π.pc code 11) (cmpR64R64Effect (π.pc code 11) 1 6) (EffectPart.reads (.flag .ZF) [.gpr 1, .gpr 6] []) (.flag .ZF)) #v[57, 6]
    (.letOp (n := 62) (.out (π.pc code 11) (cmpR64R64Effect (π.pc code 11) 1 6) (EffectPart.reads (.flag .SF) [.gpr 1, .gpr 6] []) (.flag .SF)) #v[57, 6]
    (.letOp (n := 63) (.out (π.pc code 11) (cmpR64R64Effect (π.pc code 11) 1 6) (EffectPart.reads (.flag .OF) [.gpr 1, .gpr 6] []) (.flag .OF)) #v[57, 6]
    (.letOp (n := 64) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (cmpR64R64Effect (π.pc code 11) 1 6) (Reg.operands [.gpr 1, .gpr 6] [])) #v[57, 6]
    (.letOp (n := 65) (.out (π.pc code 12) (atFlags (condHolds 15) (cmovR64R64Effect (π.pc code 12) 4 2 0)) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF]) (.reg (.gpr 2))) #v[2, 59, 61, 62, 63]
    (.letOp (n := 66) (.exec (π.pc code 12) (fun s => s.RIP = (π.pc code 12)) (atFlags (condHolds 15) (cmovR64R64Effect (π.pc code 12) 4 2 0)) (Reg.operands [.gpr 2, .gpr 0, .flag .CF, .flag .PF, .flag .AF, .flag .ZF, .flag .SF, .flag .OF] [.ZF, .SF, .OF])) #v[2, 59, 61, 62, 63]
    (.terminate (.br ⟨.local 2, RegMap.args [(0, 59), (1, 57), (2, 65), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 61), (20, 62), (21, 63), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64M64Effect (π.pc code 0) 0 (.base 7 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.base 7 (.d8 0x8)) s ((π.pc code 0) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 0) 0 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (movR64M64Effect (π.pc code 1) 2 (.base 7 (.d8 0x58))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataLoadPre (π.pc code 1) (fun s => AddrMode.addr (.base 7 (.d8 0x58)) s ((π.pc code 1) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 1) 2 (.base 7 (.d8 0x58))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.exec (π.pc code 2) (ForAllInputs (DataStorePre (π.pc code 2) (fun s => AddrMode.addr (.base 7 (.d32 0xc0)) s ((π.pc code 2) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 2) 6 (.base 7 (.d32 0xc0))) (Reg.operands [.gpr 6, .gpr 7] [])) #v[6, 7]
    (.letOp (n := 60) (.out (π.pc code 3) (subR64R64Effect (π.pc code 3) 2 0) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2, .gpr 0] []) (.reg (.gpr 2))) #v[57, 55]
    (.letOp (n := 61) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (subR64R64Effect (π.pc code 3) 2 0) (Reg.operands [.gpr 2, .gpr 0] [])) #v[57, 55]
    (.letOp (n := 62) (.exec (π.pc code 4) (ForAllInputs (DataStorePre (π.pc code 4) (fun s => AddrMode.addr (.base 7 (.d32 0xc8)) s ((π.pc code 4) + BitVec.ofNat 64 7)) 8)) (movM64R64Effect (π.pc code 4) 2 (.base 7 (.d32 0xc8))) (Reg.operands [.gpr 2, .gpr 7] [])) #v[60, 7]
    (.letOp (n := 63) (.out (π.pc code 5) (movR64M64Effect (π.pc code 5) 2 (.base 7 (.d8 0x10))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 64) (.exec (π.pc code 5) (ForAllInputs (DataLoadPre (π.pc code 5) (fun s => AddrMode.addr (.base 7 (.d8 0x10)) s ((π.pc code 5) + BitVec.ofNat 64 4)) 8)) (movR64M64Effect (π.pc code 5) 2 (.base 7 (.d8 0x10))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 65) (.out (π.pc code 6) (testR64R64Effect (π.pc code 6) 6 6) (EffectPart.reads (.flag .ZF) [.gpr 6, .gpr 6] []) (.flag .ZF)) #v[6, 6]
    (.letOp (n := 66) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (testR64R64Effect (π.pc code 6) 6 6) (Reg.operands [.gpr 6, .gpr 6] [])) #v[6, 6]
    (.letOp (n := 67) (.pure (condOp 4)) #v[65]
    (.terminate (.condBr (Fin.last 67) ⟨.local 2, RegMap.args [(0, 55), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩ ⟨.local 1, RegMap.args [(0, 55), (1, 1), (2, 63), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (19, 65), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 68⟩))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__shlim", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x40e317 : Nat := 0
noncomputable abbrev block_0x40e339 : Nat := 1
noncomputable abbrev block_0x40e349 : Nat := 2

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__shlim
