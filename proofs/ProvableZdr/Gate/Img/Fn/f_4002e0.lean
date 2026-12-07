/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_4002e0

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0xBF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x80, 0x00, 0x00, 0xBE, 0x00, 0x10, 0x00, 0x00, 0x41,
    0xBA, 0x22, 0x00, 0x10, 0x00, 0x31, 0xD2, 0x49, 0xC7, 0xC0, 0xFF, 0xFF, 0xFF, 0xFF, 0x45, 0x31,
    0xC9, 0xB8, 0x09, 0x00, 0x00, 0x00, 0x0F, 0x05, 0xC3]
  instrs := [(0x0, 10), (0xa, 5), (0xf, 6), (0x15, 2), (0x17, 7), (0x1e, 3), (0x21, 5), (0x26, 2),
    (0x28, 1)]
  relocs := []
  links := []
  offsets := (.node 0x0 (.node 0xa (.node 0x15 (.node 0x26 .nil .nil) .nil)
    (.node 0x1e .nil .nil)) (.node 0xf (.node 0x17 (.node 0x28 .nil .nil) .nil)
    (.node 0x21 .nil .nil)))
  firsts := (.node 0x0 (.node 0x7 .nil .nil) (.node 0x8 .nil .nil))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6c00807fc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2] (.node [0] .nil .nil) (.node [3] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f038 (.node 0x6c00807fc0f7fd .nil .nil) (.node 0x6c00807fc0ffff .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[4]
    (.letOp (n := 56) (.out (π.pc code 8) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 57) (.exec (π.pc code 8) (ForAllInputs (DataRetPre (π.pc code 8))) (retEffect) (Reg.operands [.gpr 4] [])) #v[4]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 56), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58) (some ⟨55, by decide⟩)))))

@[cfg_block] noncomputable def b1 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 1)) 55⟩ { target := .local 2, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64Imm64Effect (π.pc code 0) 7 0x800000000000) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64Imm64Effect (π.pc code 0) 7 0x800000000000) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1) (movR32Imm32Effect (π.pc code 1) 5 6 0x1000) (EffectPart.reads (.reg (.gpr 6)) [] []) (.reg (.gpr 6))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movR32Imm32Effect (π.pc code 1) 5 6 0x1000) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 2) (movR32Imm32Effect (π.pc code 2) 6 10 0x100022) (EffectPart.reads (.reg (.gpr 10)) [] []) (.reg (.gpr 10))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR32Imm32Effect (π.pc code 2) 6 10 0x100022) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 3) (xorR32R32Effect (π.pc code 3) 2 2 2) (EffectPart.reads (.reg (.gpr 2)) [] []) (.reg (.gpr 2))) #v[]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (xorR32R32Effect (π.pc code 3) 2 2 2) (Reg.operands [] [])) #v[]
    (.letOp (n := 63) (.out (π.pc code 4) (movR64Imm32Effect (π.pc code 4) 8 0xffffffff) (EffectPart.reads (.reg (.gpr 8)) [] []) (.reg (.gpr 8))) #v[]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64Imm32Effect (π.pc code 4) 8 0xffffffff) (Reg.operands [] [])) #v[]
    (.letOp (n := 65) (.out (π.pc code 5) (xorR32R32Effect (π.pc code 5) 3 9 9) (EffectPart.reads (.reg (.gpr 9)) [] []) (.reg (.gpr 9))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (xorR32R32Effect (π.pc code 5) 3 9 9) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 6) (movR32Imm32Effect (π.pc code 6) 5 0 0x9) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (movR32Imm32Effect (π.pc code 6) 5 0 0x9) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 67), (2, 61), (3, 3), (4, 4), (5, 5), (6, 57), (7, 55), (8, 63), (9, 65), (10, 59), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 69⟩)))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_4002e0", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4002e0 : Nat := 0
noncomputable abbrev block_0x400306 : Nat := 1
noncomputable abbrev block_0x400308 : Nat := 2

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_4002e0
