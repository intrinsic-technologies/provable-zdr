/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Movsxd
import X86Proofs.Lift.Literal
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Llama2c.Img.Fn.__lseek

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x63, 0xFF, 0x48, 0x63, 0xD2, 0xB8, 0x08, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x48, 0x89, 0xC7,
    0xE9, 0x00, 0x00, 0x00, 0x00]
  instrs := [(0x0, 3), (0x3, 3), (0x6, 5), (0xb, 2), (0xd, 3), (0x10, 5)]
  relocs := [⟨0x11, .plt32, "__syscall_ret", (-4)⟩]
  links := []
  offsets := (.node 0x0 (.node 0x3 (.node 0xb .nil .nil) (.node 0x10 .nil .nil)) (.node 0x6
    (.node 0xd .nil .nil) .nil))
  firsts := (.node 0x0 (.node 0x3 .nil .nil) (.node 0x4 .nil .nil))

noncomputable def sig : FnSig := ⟨0x6c00807fc0f3ff, 0x6dff81ffc0ffff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 2, 2] (.node [0] .nil .nil) (.node [2, 0] .nil .nil))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0f3fc (.node 0x6c00807fc0f3fd .nil .nil) (.node 0x6dff81ffc0ff7f .nil .nil))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 4) (movR64R64Effect (π.pc code 4) 7 0) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0] []) (.reg (.gpr 7))) #v[0]
    (.letOp (n := 56) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (movR64R64Effect (π.pc code 4) 7 0) (Reg.operands [.gpr 0] [])) #v[0]
    (.terminate (.br ⟨.fn "__syscall_ret", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (31, 31), (32, 32), (39, 39), (40, 40), (41, 41), (42, 42), (43, 43), (44, 44), (45, 45), (46, 46), (47, 47), (48, 48), (50, 50), (51, 51), (53, 53), (54, 54)] 57⟩)))

@[cfg_block] noncomputable def b1 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 1)) 55⟩ { target := .local 2, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (movsxdR64R32Effect (π.pc code 0) 3 7 7) (EffectPart.reads (.reg (.gpr 7)) [.gpr 7] []) (.reg (.gpr 7))) #v[7]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (movsxdR64R32Effect (π.pc code 0) 3 7 7) (Reg.operands [.gpr 7] [])) #v[7]
    (.letOp (n := 57) (.out (π.pc code 1) (movsxdR64R32Effect (π.pc code 1) 3 2 2) (EffectPart.reads (.reg (.gpr 2)) [.gpr 2] []) (.reg (.gpr 2))) #v[2]
    (.letOp (n := 58) (.exec (π.pc code 1) (fun s => s.RIP = (π.pc code 1)) (movsxdR64R32Effect (π.pc code 1) 3 2 2) (Reg.operands [.gpr 2] [])) #v[2]
    (.letOp (n := 59) (.out (π.pc code 2) (movR32Imm32Effect (π.pc code 2) 5 0 0x8) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 2) (fun s => s.RIP = (π.pc code 2)) (movR32Imm32Effect (π.pc code 2) 5 0 0x8) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 1, RegMap.args [(0, 59), (2, 57), (3, 3), (4, 4), (5, 5), (6, 6), (7, 55), (8, 8), (9, 9), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 61⟩)))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) .nil .nil) (.node (b2 π) .nil .nil))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"__lseek", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x410a62 : Nat := 0
noncomputable abbrev block_0x410a6d : Nat := 1
noncomputable abbrev block_0x410a6f : Nat := 2

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 3 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 3 (by kernel_decide)

end ProvableZdr.Llama2c.Img.Fn.__lseek
