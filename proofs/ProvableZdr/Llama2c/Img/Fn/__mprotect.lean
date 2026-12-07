/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Add
import X86Proofs.Lift.Generated.Footprints.And
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__mprotect

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x89, 0xF8, 0x48, 0x81, 0xE7, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0x83, 0xEC, 0x08, 0x48, 0x63,
    0xD2, 0x48, 0x8D, 0xB4, 0x30, 0xFF, 0x0F, 0x00, 0x00, 0xB8, 0x0A, 0x00, 0x00, 0x00, 0x48, 0x81,
    0xE6, 0x00, 0xF0, 0xFF, 0xFF, 0x48, 0x29, 0xFE, 0x0F, 0x05, 0x48, 0x89, 0xC7, 0xE8, 0x00, 0x00,
    0x00, 0x00, 0x48, 0x83, 0xC4, 0x08, 0xC3]
  instrs := [(0x0, 3), (0x3, 7), (0xa, 4), (0xe, 3), (0x11, 8), (0x19, 5), (0x1e, 7), (0x25, 3),
    (0x28, 2), (0x2a, 3), (0x2d, 5), (0x32, 4), (0x36, 1)]
  relocs := [⟨0x2e, .plt32, "__syscall_ret", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0xe (.node 0x25 .nil .nil) (.node 0x32 .nil .nil))
    (.node 0x19 (.node 0x2a .nil .nil) .nil)) (.node 0xa (.node 0x11 (.node 0x28 .nil .nil)
    (.node 0x36 .nil .nil)) (.node 0x1e (.node 0x2d .nil .nil) .nil)))
  firsts := (.node 0x0 (.node 0x8 (.node 0xb .nil .nil) .nil) (.node 0x9 .nil .nil))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2, 2, 2, 2, 2, 2] (.node [0] (.node [2, 3] .nil .nil) .nil)
    (.node [2, 3] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fc (.node 0x6c00807fc0f3fd (.node 0x6dff81ffc0ffff .nil .nil) .nil)
    (.node 0x6dff81ffc0ff7f .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 11) (addR64Imm8Effect (π.pc code 11) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 11) (fun s => s.RIP = (π.pc code 11)) (addR64Imm8Effect (π.pc code 11) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.target) [.gpr 4] []) (.target)) #v[55]
    (.letOp (n := 58) (.out (π.pc code 12) (retEffect) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 59) (.exec (π.pc code 12) (ForAllInputs (DataRetPre (π.pc code 12))) (retEffect) (Reg.operands [.gpr 4] [])) #v[55]
    (.terminate (.ret (RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 58), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60) (some ⟨57, by decide⟩)))))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 9) (movR64R64Effect (π.pc code 9) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 9) (fun s => s.RIP = (π.pc code 9)) (movR64R64Effect (π.pc code 9) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.letOp (n := 57) (.out (π.pc code 10) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 11)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 58) (.exec (π.pc code 10) (ForAllInputs (DataPushPre (π.pc code 10))) (callEffect (fun _ => (π.sym "__syscall_ret")) (π.pc code 11)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 59) (.const ⟨64, π.pc code 11⟩) #v[]
    (.terminate (.call ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 3, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

@[cfg_block] noncomputable def b1 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 1)) 55⟩ { target := .local 2, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movR64R64Effect (π.pc code 0) 0 7) (EffectPart.reads (.reg (.gpr 0)) [.gpr 7] []) (.reg (.gpr 0))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movR64R64Effect (π.pc code 0) 0 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (andR64Imm32Effect (π.pc code 1) 7 0xfffff000) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (andR64Imm32Effect (π.pc code 1) 7 0xfffff000) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 59) (.out (π.pc code 2) (subR64Imm8Effect (π.pc code 2) 4 0x8) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (subR64Imm8Effect (π.pc code 2) 4 0x8) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 61) (.out (π.pc code 3) (movsxdR64R32Effect (π.pc code 3) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 62) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (movsxdR64R32Effect (π.pc code 3) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 63) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 6 (.sib 0 (some 6) 0 (.d32 0xfff))) (EffectPart.reads (.reg (.gpr 6)) [.gpr 0, .gpr 6] []) (.reg (.gpr 6))) #v[55, 6]
    (.letOp (n := 64) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 6 (.sib 0 (some 6) 0 (.d32 0xfff))) (Reg.operands [.gpr 0, .gpr 6] [])) #v[55, 6]
    (.letOp (n := 65) (.out (π.pc code 5) (movR32Imm32Effect (π.pc code 5) 5 0 0xa) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 66) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (movR32Imm32Effect (π.pc code 5) 5 0 0xa) (Reg.operands [] [])) #v[]
    (.letOp (n := 67) (.out (π.pc code 6) (andR64Imm32Effect (π.pc code 6) 6 0xfffff000) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6] []) (.reg (.gpr 6))) #v[63]
    (.letOp (n := 68) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (andR64Imm32Effect (π.pc code 6) 6 0xfffff000) (Reg.operands [.gpr 6] [])) #v[63]
    (.letOp (n := 69) (.out (π.pc code 7) (subR64R64Effect (π.pc code 7) 6 7) (EffectPart.reads (.reg (.gpr 6)) [.gpr 6, .gpr 7] []) (.reg (.gpr 6))) #v[67, 57]
    (.letOp (n := 70) (.exec (π.pc code 7) (fun s => s.RIP = (π.pc code 7)) (subR64R64Effect (π.pc code 7) 6 7) (Reg.operands [.gpr 6, .gpr 7] [])) #v[67, 57]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 65), (2, 61), (3, 3), (4, 59), (5, 5), (6, 69), (7, 57), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 71⟩)))))))))))))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__mprotect", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x4083cd : Nat := 0
noncomputable abbrev block_0x4083f5 : Nat := 1
noncomputable abbrev block_0x4083f7 : Nat := 2
noncomputable abbrev block_0x4083ff : Nat := 3

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 4 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 4 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__mprotect
