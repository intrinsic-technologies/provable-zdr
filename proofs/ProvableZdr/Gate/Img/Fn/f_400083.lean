/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Lift.Seg
import X86Proofs.CFG.EvalAttr
import X86Proofs.Lift.Footprint
import X86Proofs.Lift.Generated.Footprints.Call
import X86Proofs.Lift.Generated.Footprints.Lea
import X86Proofs.Lift.Generated.Footprints.Mov
import X86Proofs.Lift.Generated.Footprints.Stos
import X86Proofs.Lift.Generated.Footprints.Sub
import X86Proofs.Lift.Generated.Footprints.Xor
import X86Proofs.Lift.Literal
import X86Proofs.Lift.Rep
import X86Proofs.VM.Func
import X86Proofs.VM.Table

namespace ProvableZdr.Gate.Img.Fn.f_400083

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

noncomputable def code : FuncCode where
  bytes := [0x48, 0x8D, 0x25, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00, 0x00, 0xE8, 0x00, 0x00, 0x00,
    0x00, 0x31, 0xC0, 0x48, 0x8D, 0x3D, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8D, 0x0D, 0x00, 0x00, 0x00,
    0x00, 0x48, 0x29, 0xF9, 0xF3, 0xAA, 0xB8, 0x22, 0x00, 0x00, 0x00, 0x0F, 0x05, 0xEB, 0xF7]
  instrs := [(0x0, 7), (0x7, 5), (0xc, 5), (0x11, 2), (0x13, 7), (0x1a, 7), (0x21, 3), (0x24, 2),
    (0x26, 5), (0x2b, 2), (0x2d, 2)]
  relocs := [⟨0x3, .pc32, "*ABS*", 4513788⟩, ⟨0x8, .plt32, "f_4005f0", (-4)⟩,
    ⟨0xd, .plt32, "f_400047", (-4)⟩, ⟨0x16, .pc32, "*ABS*", 4227068⟩,
    ⟨0x1d, .pc32, "*ABS*", 5588772⟩]
  links := []
  offsets := (.node 0x0 (.node 0x7 (.node 0x11 (.node 0x24 .nil .nil) .nil) (.node 0x1a
    (.node 0x2b .nil .nil) .nil)) (.node 0xc (.node 0x13 (.node 0x26 .nil .nil) .nil) (.node 0x21
    (.node 0x2d .nil .nil) .nil)))
  firsts := (.node 0x0 (.node 0x2 (.node 0x7 .nil .nil) (.node 0x9 .nil .nil)) (.node 0x3
    (.node 0x8 .nil .nil) (.node 0xa .nil .nil)))

noncomputable def sig : FnSig := ⟨0x6c00807fc0ffff, 0x6c00807fc0f3ff⟩

noncomputable def countsTable : Table (List Nat) :=
  (.node [2, 3] (.node [3] (.node [4] .nil .nil) (.node [0] .nil .nil)) (.node [2, 2, 2, 2]
    (.node [2] .nil .nil) (.node [0] .nil .nil)))

noncomputable def counts (b : Nat) : List Nat := countsTable.getD b []

noncomputable def liveTable : NatTable :=
  (.node 0x6c00807fc0ffef (.node 0x6c00807fc0ffff (.node 0x4007c7 .nil .nil)
    (.node 0x7c5 .nil .nil)) (.node 0x400744 (.node 0x7c4 .nil .nil) (.node 0x7c4 .nil .nil)))

noncomputable def live (b : Nat) : Nat := liveTable.get b

@[cfg_block] noncomputable def b6 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.br ⟨.local 4, RegMap.args (entryMap (live 6)) 55⟩)

@[cfg_block] noncomputable def b5 (_π : Placement) : Body LinuxUser.KernelData :=
  .terminate (.call ⟨.sys, RegMap.args (entryMap (live 5)) 55⟩ { target := .local 6, kept := #v[], arity := rfl, guard := none })

@[cfg_block] noncomputable def b4 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 8) (movR32Imm32Effect (π.pc code 8) 5 0 0x22) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 8) (fun s => s.RIP = (π.pc code 8)) (movR32Imm32Effect (π.pc code 8) 5 0 0x22) (Reg.operands [] [])) #v[]
    (.terminate (.br ⟨.local 5, RegMap.args [(0, 55), (2, 2), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10)] 57⟩)))

@[cfg_block] noncomputable def b3 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 7) (repStosStepEffect 8 (π.pc code 7) 2) (EffectPart.reads (.reg (.gpr 7)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 7))) #v[0, 7, 1, 22]
    (.letOp (n := 56) (.out (π.pc code 7) (repStosStepEffect 8 (π.pc code 7) 2) (EffectPart.reads (.reg (.gpr 1)) [.gpr 0, .gpr 7, .gpr 1, .df] []) (.reg (.gpr 1))) #v[0, 7, 1, 22]
    (.letOp (n := 57) (.exec (π.pc code 7) (ForAllInputs (RepStosStepPre (π.pc code 7) 1)) (repStosStepEffect 8 (π.pc code 7) 2) (Reg.operands [.gpr 0, .gpr 7, .gpr 1, .df] [])) #v[0, 7, 1, 22]
    (.letOp (n := 58) (.pure nonzeroOp) #v[56]
    (.terminate (.condBr (Fin.last 58) ⟨.local 3, RegMap.args [(0, 0), (1, 56), (2, 2), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (22, 22)] 59⟩ ⟨.local 4, RegMap.args [(0, 0), (1, 56), (2, 2), (6, 6), (7, 55), (8, 8), (9, 9), (10, 10), (22, 22)] 59⟩)))))

@[cfg_block] noncomputable def b2 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 3) (xorR32R32Effect (π.pc code 3) 2 0 0) (EffectPart.reads (.reg (.gpr 0)) [] []) (.reg (.gpr 0))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 3) (fun s => s.RIP = (π.pc code 3)) (xorR32R32Effect (π.pc code 3) 2 0 0) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 4) (leaR64Effect (π.pc code 4) 7 (.rip (π.rel32 code 3))) (EffectPart.reads (.reg (.gpr 7)) [] []) (.reg (.gpr 7))) #v[]
    (.letOp (n := 58) (.exec (π.pc code 4) (fun s => s.RIP = (π.pc code 4)) (leaR64Effect (π.pc code 4) 7 (.rip (π.rel32 code 3))) (Reg.operands [] [])) #v[]
    (.letOp (n := 59) (.out (π.pc code 5) (leaR64Effect (π.pc code 5) 1 (.rip (π.rel32 code 4))) (EffectPart.reads (.reg (.gpr 1)) [] []) (.reg (.gpr 1))) #v[]
    (.letOp (n := 60) (.exec (π.pc code 5) (fun s => s.RIP = (π.pc code 5)) (leaR64Effect (π.pc code 5) 1 (.rip (π.rel32 code 4))) (Reg.operands [] [])) #v[]
    (.letOp (n := 61) (.out (π.pc code 6) (subR64R64Effect (π.pc code 6) 1 7) (EffectPart.reads (.reg (.gpr 1)) [.gpr 1, .gpr 7] []) (.reg (.gpr 1))) #v[59, 57]
    (.letOp (n := 62) (.exec (π.pc code 6) (fun s => s.RIP = (π.pc code 6)) (subR64R64Effect (π.pc code 6) 1 7) (Reg.operands [.gpr 1, .gpr 7] [])) #v[59, 57]
    (.terminate (.br ⟨.local 3, RegMap.args [(0, 55), (1, 61), (2, 2), (6, 6), (7, 57), (8, 8), (9, 9), (10, 10), (22, 22)] 63⟩)))))))))

@[cfg_block] noncomputable def b1 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 2) (callEffect (fun _ => (π.sym "f_400047")) (π.pc code 3)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[4]
    (.letOp (n := 56) (.exec (π.pc code 2) (ForAllInputs (DataPushPre (π.pc code 2))) (callEffect (fun _ => (π.sym "f_400047")) (π.pc code 3)) (Reg.operands [.gpr 4] [])) #v[4]
    (.letOp (n := 57) (.const ⟨64, π.pc code 3⟩) #v[]
    (.terminate (.call ⟨.fn "f_400047", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 55), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 58⟩ { target := .local 2, kept := #v[], arity := rfl, guard := some (Fin.last 57) }))))

@[cfg_block] noncomputable def b0 (π : Placement) : Body LinuxUser.KernelData :=
  .letOp (n := 55) (.out (π.pc code 0) (leaR64Effect (π.pc code 0) 4 (.rip (π.rel32 code 0))) (EffectPart.reads (.reg (.gpr 4)) [] []) (.reg (.gpr 4))) #v[]
    (.letOp (n := 56) (.exec (π.pc code 0) (fun s => s.RIP = (π.pc code 0)) (leaR64Effect (π.pc code 0) 4 (.rip (π.rel32 code 0))) (Reg.operands [] [])) #v[]
    (.letOp (n := 57) (.out (π.pc code 1) (callEffect (fun _ => (π.sym "f_4005f0")) (π.pc code 2)) (EffectPart.reads (.reg (.gpr 4)) [.gpr 4] []) (.reg (.gpr 4))) #v[55]
    (.letOp (n := 58) (.exec (π.pc code 1) (ForAllInputs (DataPushPre (π.pc code 1))) (callEffect (fun _ => (π.sym "f_4005f0")) (π.pc code 2)) (Reg.operands [.gpr 4] [])) #v[55]
    (.letOp (n := 59) (.const ⟨64, π.pc code 2⟩) #v[]
    (.terminate (.call ⟨.fn "f_4005f0", RegMap.args [(0, 0), (1, 1), (2, 2), (3, 3), (4, 57), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9), (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29), (30, 30), (39, 39), (50, 50), (51, 51), (53, 53), (54, 54)] 60⟩ { target := .local 1, kept := #v[], arity := rfl, guard := some (Fin.last 59) }))))))

noncomputable def blockTable (π : Placement) : Table (Body LinuxUser.KernelData) :=
  (.node (b0 π) (.node (b1 π) (.node (b3 π) .nil .nil) (.node (b5 π) .nil .nil)) (.node (b2 π)
    (.node (b4 π) .nil .nil) (.node (b6 π) .nil .nil)))

noncomputable def ir (π : Placement) : Func LinuxUser.KernelData where
  blocks b := (blockTable π).get? b
  counts := counts
  live := live
  sig := sig

noncomputable def fn : LiftedFn LinuxUser.KernelData := ⟨"f_400083", code, sig, ir⟩

/-! Each block's number by its first instruction's address in the binary. -/

noncomputable abbrev block_0x400083 : Nat := 0
noncomputable abbrev block_0x40008f : Nat := 1
noncomputable abbrev block_0x400094 : Nat := 2
noncomputable abbrev block_0x4000a7 : Nat := 3
noncomputable abbrev block_0x4000a9 : Nat := 4
noncomputable abbrev block_0x4000ae : Nat := 5
noncomputable abbrev block_0x4000b0 : Nat := 6

/-- No block past the last, at any placement. -/
theorem blocks_past (π : Placement) : ∀ b, 7 ≤ b → (ir π).blocks b = none :=
  Table.get?_eq_none (blockTable π) 7 (by kernel_decide)

end ProvableZdr.Gate.Img.Fn.f_400083
