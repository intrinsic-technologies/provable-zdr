/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn._start_c

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x8B, 0x37, 0x48, 0x8D, 0x57, 0x08, 0x49, 0xC7, 0xC0, 0x53, 0x20, 0x41, 0x00, 0x45, 0x31, 0xC9,
    0x48, 0xC7, 0xC1, 0x00, 0x10, 0x40, 0x00, 0x48, 0xC7, 0xC7, 0x90, 0x10, 0x40, 0x00, 0xE9, 0x00,
    0x00, 0x00, 0x00]
  instrs := [(0x0, 2), (0x2, 4), (0x6, 7), (0xd, 3), (0x10, 7), (0x17, 7), (0x1e, 5)]
  relocs := [⟨0x1f, .plt32, "__libc_start_main", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x2 (.node 0xd .nil .nil) (.node 0x17 .nil .nil)) (.node 0x6
    (.node 0x10 .nil .nil) (.node 0x1e .nil .nil)))
  firsts := (.node 0x0 .nil .nil)

noncomputable def sig : FnSig := ⟨0x6dff81ffc0fbff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 0] .nil .nil)

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6dff81ffc0f8b9 .nil .nil)

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR32M32LowEffect (π.pc code 0) 6 (.base 7 .none)) (EffectPart.reads (.reg (.gpr 6)) [.gpr 7] []) (.reg (.gpr 6))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (ForAllInputs (DataLoadPre (π.pc code 0) (fun s => AddrMode.addr (.base 7 .none) s ((π.pc code 0) + BitVec.ofNat 64 2)) 4)) (movR32M32LowEffect (π.pc code 0) 6 (.base 7 .none)) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (leaR64Effect (π.pc code 1) 2 (.base 7 (.d8 0x8))) (EffectPart.reads (.reg (.gpr 2)) [.gpr 7] []) (.reg (.gpr 2))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (leaR64Effect (π.pc code 1) 2 (.base 7 (.d8 0x8))) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (movR64Imm32Effect (π.pc code 2) 8 0x412053) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR64Imm32Effect (π.pc code 2) 8 0x412053) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (xorR32R32Effect (π.pc code 3) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (xorR32R32Effect (π.pc code 3) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64Imm32Effect (π.pc code 4) 1 0x401000) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64Imm32Effect (π.pc code 4) 1 0x401000) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (movR64Imm32Effect (π.pc code 5) 7 0x401090) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR64Imm32Effect (π.pc code 5) 7 0x401090) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.fn "__libc_start_main", RegMap.args [(0, 0), (1, 63), (2, 57), (3, 3), (4, 4), (5, 5), (6, 55), (7, 65), (8, 59), (9, 61), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 67⟩)))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) .nil .nil)

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"_start_c", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x401434 : Nat := 0

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 1 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 1 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn._start_c
